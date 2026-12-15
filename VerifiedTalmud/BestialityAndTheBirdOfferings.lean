import VerifiedTalmud.Catalog
/-! 85b:8–10. The first flag marks Rabbi Akiva’s view, the second a defect that does not disqualify birds. Blemished animals stay because a blemish is fit in birds; since he does not validate an animal used for bestiality, Rabba infers bestiality disqualifies birds too. The first flag marks a slaughtered bird, the second a disqualified kind such as one used for bestiality. All the listed kinds render garments impure in the gullet, like the carcass of a kosher bird, so slaughter does not help them. -/
namespace Talmud.BestialityAndTheBirdOfferings
open Catalog

def paragraph8 : List String := ["כל", "היכא", "דאיתיה", "ברובע", "איתיה", "בנרבע", "כל", "היכא", "דליתיה", "ברובע", "ליתיה", "בנרבע", "או", "דלמא", "הרי", "נעבדה", "בו", "עבירה"]
def paragraph9 : List String := ["אמר", "רבה", "ת\"ש", "ר\"ע", "מכשיר", "בבעלי", "מומין", "ואם", "איתא", "נכשיר", "נמי", "בנרבע", "הואיל", "וכשר", "בעופות", "שמע", "מינה"]
def paragraph10 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אף", "אנן", "נמי", "תנינא", "הנרבע", "והמוקצה", "והנעבד", "ואתנן", "ומחיר", "וטומטום", "ואנדרוגינוס", "כולן", "מטמאין", "בגדים", "אבית", "הבליעה", "ש\"מ:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev staysOnAltar (akivaView fitInBirds : Bool) : Bool := akivaView && fitInBirds
abbrev defilesInGullet (slaughteredBird unfitKind : Bool) : Bool := slaughteredBird && unfitKind

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 18).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 21).take 1 = ["ר\"ע"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 35).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 21).take 4 = ["ר\"ע", "מכשיר", "בבעלי", "מומין"]) ∧
    (staysOnAltar true true = true ∧ staysOnAltar true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 51).take 5 = ["כולן", "מטמאין", "בגדים", "אבית", "הבליעה"]) ∧
    (defilesInGullet true true = true ∧ defilesInGullet false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BestialityAndTheBirdOfferings
