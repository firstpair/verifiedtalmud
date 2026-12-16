import VerifiedTalmud.Catalog
/-! 57a:18. The same name appears in the objection and in the reply formula. The first occurrence bears a prefixed dalet. Read with the opening of 57b. Hiyya bar Rav can attribute the clause to Meir, who grants one karpef per city. For two cities this adds one width over the shared allowance. -/
namespace Talmud.TheProposedRefutationOfHiyyaBarRav
open Catalog

def words : List String := ["לימא", "תיהוי", "תיובתיה", "דחייא", "בר", "רב", "אמר", "לך", "חייא", "בר", "רב"]

abbrev allowance121 (perCity : Bool) (unitWidth : Nat) := if perCity then unitWidth + unitWidth else unitWidth

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((words.drop 8).take 3 = ["חייא", "בר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 0).take 6 = ["לימא", "תיהוי", "תיובתיה", "דחייא", "בר", "רב"] ∧
     (words.drop 6).take 5 = ["אמר", "לך", "חייא", "בר", "רב"]) ∧
    (words[3]!.toList.drop 1 = words[8]!.toList ∧ words.drop 9 = ["בר","רב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Nat) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 6).take 5 = ["אמר", "לך", "חייא", "בר", "רב"]) ∧
    (allowance121 true w - allowance121 false w = w) := by
  refine ⟨by decide, ?_⟩
  simp [allowance121]

end Talmud.TheProposedRefutationOfHiyyaBarRav
