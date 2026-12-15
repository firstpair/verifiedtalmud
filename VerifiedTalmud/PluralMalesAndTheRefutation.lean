import VerifiedTalmud.Catalog
/-! 9a:13. The objection distinguishes inherent sanctity. The response invokes the plural males in the citation as a basis for considering both firstborn. Both occurrences of the refutation marker surround Abaye’s name, indicating a conclusive refutation. -/
namespace Talmud.PluralMalesAndTheRefutation
open Catalog

def words : List String := ["והא", "כי", "כתיב", "האי", "בקדושת", "הגוף", "הוא", "דכתיב", "אלא", "משום", "שנאמר", "הזכרים", "לה'", "תיובתא", "דאביי", "תיובתא"]

abbrev basis := (words.drop 11).take 2
abbrev conclusion := words.drop 13

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 4 = ["בקדושת", "הגוף", "הוא", "דכתיב"] ∧
     (words.drop 8).take 5 = ["אלא", "משום", "שנאמר", "הזכרים", "לה'"]) ∧
    (basis = ["הזכרים","לה'"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 3 = ["תיובתא", "דאביי", "תיובתא"]) ∧
    (conclusion = ["תיובתא","דאביי","תיובתא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PluralMalesAndTheRefutation
