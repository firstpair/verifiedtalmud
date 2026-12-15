import VerifiedTalmud.Catalog
/-! 3b:7–8. A nazirite vow takes effect at once, so delay seems impossible; a vow “when I wish” imposes nothing yet, so there is no delay either. The first flag marks a vow left to his wish, the second Rava’s formula tied to his death. One who says “I will not depart the world until I become a nazirite” is a nazirite from that moment, since he may die at any time, as with a bill of divorce effective one hour before death. -/
namespace Talmud.NotDepartingUntilANazirite
open Catalog

def paragraph7 : List String := ["בל", "תאחר", "דנזירות", "היכי", "משכחת", "לה", "כיון", "דאמר", "הריני", "נזיר", "הוה", "ליה", "נזיר", "אכל", "קם", "ליה", "בבל", "יאכל", "באומר", "לכשארצה", "אהא", "נזיר", "ואי", "אמר", "כשארצה", "ליכא", "בל", "תאחר"]
def paragraph8 : List String := ["אמר", "רבא", "כגון", "דאמר", "לא", "איפטר", "מן", "העולם", "עד", "שאהא", "נזיר", "דמן", "ההיא", "שעתא", "הוה", "ליה", "נזיר", "מידי", "דהוה", "האומר", "לאשתו", "הרי", "זו", "גיטיך", "שעה", "אחת", "קודם", "מיתתי", "אסורה", "לאכול", "בתרומה", "מיד", "אלמא", "אמרינן", "כל", "שעתא", "ושעתא", "דילמא", "מיית", "הכא", "נמי", "לאלתר", "הוי", "נזיר", "דאמרינן", "דילמא", "השתא", "מיית"]

def words : List String := paragraph7 ++ paragraph8
abbrev bindsNow (conditional untilDeath : Bool) : Bool := !conditional || untilDeath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 28).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["ואי", "אמר", "כשארצה", "ליכא", "בל", "תאחר"]) ∧
    (bindsNow true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 7 = ["לא", "איפטר", "מן", "העולם", "עד", "שאהא", "נזיר"]) ∧
    (bindsNow c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NotDepartingUntilANazirite
