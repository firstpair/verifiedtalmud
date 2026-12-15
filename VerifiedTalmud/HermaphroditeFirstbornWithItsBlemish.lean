import VerifiedTalmud.Catalog
/-! 41b:3–4. The flags mark that the animal is a hermaphrodite and that we follow Rabbi Yishmael. A hermaphrodite is a firstborn that comes with its own blemish. רבי אילעאי is the Tanna Rabbi Ilai (rabbi-ilai-(i)). The flags mark that the animal is male and that it is a tumtum or hermaphrodite. The extra word excludes those, so only a definite male is fit. -/
namespace Talmud.HermaphroditeFirstbornWithItsBlemish
open Catalog

def paragraph3 : List String := ["ת\"ש", "ר'", "אילעאי", "אומר", "משום", "ר'", "ישמעאל", "אנדרוגינוס", "בכור", "הוא", "ומומו", "עמו", "ש\"מ", "מיפשט", "פשיטא", "ליה", "ודילמא", "אם", "תימצא", "לומר", "קאמר"]
def paragraph4 : List String := ["ת\"ש", "(ויקרא", "א", "ג)", "זכר", "ולא", "נקבה", "כשהוא", "אומר", "למטה", "זכר", "שאין", "ת\"ל", "מה", "ת\"ל", "להוציא", "טומטום", "ואנדרוגינוס"]

def words : List String := paragraph3 ++ paragraph4
abbrev firstbornWithBlemish (hermaphrodite yishmaelView : Bool) : Bool := hermaphrodite && yishmaelView
abbrev fitBurntOffering (male tumtumOrHermaphrodite : Bool) : Bool := male && !tumtumOrHermaphrodite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 1).take 2 = ["ר'", "אילעאי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (h y : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 5 = ["אנדרוגינוס", "בכור", "הוא", "ומומו", "עמו"]) ∧
    (firstbornWithBlemish h y = true ↔ h = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases y <;> decide

theorem consequence (m t : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 36).take 3 = ["להוציא", "טומטום", "ואנדרוגינוס"]) ∧
    (fitBurntOffering m t = true ↔ m = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

end Talmud.HermaphroditeFirstbornWithItsBlemish
