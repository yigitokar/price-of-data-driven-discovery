import PriceOfDiscovery.Bridge
import PriceOfDiscovery.Sanity
import PriceOfDiscovery.Theorem4d
import PriceOfDiscovery.Example4

/-!
# Axiom check

`lake build` fails here if a theorem depends on `sorry` or on any axiom other than the three
standard axioms of Lean and mathlib (`propext`, `Classical.choice`, `Quot.sound`).
-/

open PriceOfDiscovery.Design

/-- info: 'PriceOfDiscovery.Design.theorem2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theorem2a

/-- info: 'PriceOfDiscovery.Design.theorem2b_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theorem2b_eq

/-- info: 'PriceOfDiscovery.Design.theorem2b_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theorem2b_le

/-- info: 'PriceOfDiscovery.Design.conditionally_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conditionally_valid

/-- info: 'PriceOfDiscovery.Design.idealTest_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idealTest_level

/-- info: 'PriceOfDiscovery.Design.theorem2c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theorem2c

/-- info: 'PriceOfDiscovery.Design.idealTest_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms idealTest_valid

/-- info: 'PriceOfDiscovery.Design.law_tilt_dropped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms law_tilt_dropped

/-- info: 'PriceOfDiscovery.Design.rawK_eq_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rawK_eq_orders

/-- info: 'PriceOfDiscovery.Design.card_dropped_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_dropped_eq

/-- info: 'PriceOfDiscovery.Design.example₀_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms example₀_nonempty

/-- info: 'PriceOfDiscovery.Design.proposalLaw_eq_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proposalLaw_eq_orders

/-- info: 'PriceOfDiscovery.Design.example₀_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms example₀_pos

/-- info: 'PriceOfDiscovery.theorem4d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PriceOfDiscovery.theorem4d

/-- info: 'PriceOfDiscovery.theorem4d_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PriceOfDiscovery.theorem4d_uniform

/-- info: 'PriceOfDiscovery.Example4.applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PriceOfDiscovery.Example4.applies
