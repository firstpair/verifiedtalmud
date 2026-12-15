import VerifiedTalmud.Catalog
/-! 15b:9. The flag marks liability for each act. If he is liable for each, he brings five sin offerings; if one covers all, he brings one. For a single offering both answers give the same count, so Rabbi Akiva asked about five slaughtered in one lapse, and the Sages answered that they had not heard a ruling. -/
namespace Talmud.FiveOfferingsOutsideOneLapse
open Catalog

def words : List String := ["מתני׳", "ועוד", "שאלו", "ר'", "עקיבא", "השוחט", "ה'", "זבחים", "בחוץ", "בהעלם", "אחת", "מהו", "חייב", "על", "כל", "אחת", "ואחת", "או", "אחת", "על", "כולן", "אמרו", "לו", "לא", "שמענו"]

abbrev sinOfferings (perEach : Bool) (n : Nat) : Nat := if perEach then n else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 2 = ["ר'", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 9 = ["חייב", "על", "כל", "אחת", "ואחת", "או", "אחת", "על", "כולן"]) ∧
    (sinOfferings true 5 = 5 ∧ sinOfferings false 5 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 4 = ["אמרו", "לו", "לא", "שמענו"]) ∧
    (sinOfferings p 1 = 1) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FiveOfferingsOutsideOneLapse
