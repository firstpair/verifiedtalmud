import VerifiedTalmud.Catalog
/-! 1:1:2. Use the stated size for the opening class. This does not derive the number from the later arguments. Keep the initial suggestion hypothetical. The shared procedure concerns verification and examination alone, without equating court sizes. -/
namespace Talmud.ThreeJudgesAndTheProposedCommonProcedure
open Catalog

def words : List String := ["הלכה:", "דִּינֵי", "מָמוֹנוֹת", "בִּשְׁלשָׁה", "כול׳.", "מְנָן", "תֵּיתִי", "לֵיהּ.", "וְהָיוּ", "אֵלֶּה", "לָכֶם", "לְחֻקַּת", "מִשְׁפָּט.", "הָיִיתִי", "אוֹמֵר.", "אֶחָד", "דִּינֵי", "מָמוֹנוֹת", "וְאֶחָד", "דִּינֵי", "נְפָשׁוֹת", "בִּדְרִישָׁה", "וּבַחֲקִירָה."]

abbrev panel1167 (n : Nat) := n = 3
abbrev proposed1167 (_civil verify examine : Bool) := verify && examine

theorem textualCase (n k : Nat) :
    ((words.drop 1).take 4 = ["דִּינֵי", "מָמוֹנוֹת", "בִּשְׁלשָׁה", "כול׳."]) ∧
    (panel1167 n → n ≠ 2*k) := by
  refine ⟨by decide, ?_⟩
  unfold panel1167
  omega

theorem consequence (v e : Bool) :
    ((words.drop 13).take 10 = ["הָיִיתִי", "אוֹמֵר.", "אֶחָד", "דִּינֵי", "מָמוֹנוֹת", "וְאֶחָד", "דִּינֵי", "נְפָשׁוֹת", "בִּדְרִישָׁה", "וּבַחֲקִירָה."]) ∧
    (proposed1167 true v e = proposed1167 false v e ∧ (proposed1167 true v e = true ↔ v = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases e <;> decide

end Talmud.ThreeJudgesAndTheProposedCommonProcedure
