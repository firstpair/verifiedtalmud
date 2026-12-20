import VerifiedTalmud.Catalog
/-! 97a:16, 97a:21. Hold a lesser offering in the pot. Abaye retains its independent need for scouring. Rava invokes Rabbi Shimon, who exempts it. Both would require scouring if the stricter meat imparts flavor. Model this transfer as contact with absorption. A rule using mere touch overstates the result in exactly one circumstance. -/
namespace Talmud.FlavorAndContact
open Catalog

def paragraph16 : List String := ["נהי", "דקדשי", "קדשים", "לא", "בעו", "קדשים", "קלים", "ניבעי"]
def paragraph21 : List String := ["רקיק", "שהגיע", "ברקיק", "כו':", "ת\"ר", "כל", "אשר", "יגע", "יכול", "אפי'", "שלא", "בלע", "ת\"ל", "בבשרה"]
def context97ap17 : List String := ["אמר", "אביי", "מאי", "אין", "טעונין", "דקאמר", "קדשי", "קדשים", "אבל", "קדשים", "קלים", "טעונין", "רבא", "אמר", "הא", "מני", "ר\"ש", "היא", "דאמר", "קדשים", "קלים", "אין", "טעונין", "מריקה", "ושטיפה"]
def context97ap15 : List String := ["אין", "בהן", "בנותן", "טעם", "אין", "הקלין", "נאכלין", "כחמורים", "ואין", "טעונין", "מריקה", "ושטיפה", "ואין", "פוסלין", "במגע"]
def context97bp1 : List String := ["עד", "שיבלע", "בבשרה"]
def words : List String := paragraph16 ++ paragraph21

def scour (lesserByItself imparts : Bool) := imparts || lesserByItself
def transfers (touch takesIn : Bool) := touch && takesIn

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context97ap17.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context97ap17.drop 12).take 2 = ["רבא", "אמר"]) else
  if p = «shimon-bar-yochai» then decide ((context97ap17.drop 16).take 2 = ["ר\"ש", "היא"]) else
  false

theorem twoAccounts (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context97ap15.drop 0).take 4 = ["אין", "בהן", "בנותן", "טעם"] ∧
     (words.drop 0).take 8 = ["נהי", "דקדשי", "קדשים", "לא", "בעו", "קדשים", "קלים", "ניבעי"]) ∧
    (scour true f ≠ scour false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem wafer (t a : Bool) :
    ((context97bp1.drop 0).take 3 = ["עד", "שיבלע", "בבשרה"] ∧
     (words.drop 8).take 3 = ["רקיק", "שהגיע", "ברקיק"] ∧
     (words.drop 16).take 6 = ["יכול", "אפי'", "שלא", "בלע", "ת\"ל", "בבשרה"]) ∧
    (transfers t a ≠ t ↔ t = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

end Talmud.FlavorAndContact
