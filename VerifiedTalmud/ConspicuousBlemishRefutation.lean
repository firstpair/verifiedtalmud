import VerifiedTalmud.Catalog
/-! 28b:1–2. A blemished animal is disqualified with a visible blemish; an animal used in bestiality has no visible defect, so the inference does not reach it. The first flag is that the blemished animal’s defect is visible; the second that the bestiality animal’s defect is visible. Since the argument fails, the verse “from the cattle” is needed to exclude an animal that copulated with a person or was the object of bestiality. -/
namespace Talmud.ConspicuousBlemishRefutation
open Catalog

def paragraph1 : List String := ["אמר", "רב", "אשי", "משום", "דאיכא", "למימר", "מעיקרא", "דדינא", "פירכא", "מה", "לבעל", "מום", "שכן", "מומו", "ניכר"]
def paragraph2 : List String := ["תאמר", "ברובע", "ונרבע", "שאין", "מומו", "ניכר", "הואיל", "ואין", "מומו", "ניכר", "יהא", "כשר", "לגבי", "מזבח", "ת\"ל", "(ויקרא", "א,", "ב)", "מן", "הבהמה", "להוציא", "רובע", "ונרבע"]

def words : List String := paragraph1 ++ paragraph2
abbrev fortioriHolds (blemishConspicuous otherConspicuous : Bool) := !blemishConspicuous || otherConspicuous

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 6 = ["מה", "לבעל", "מום", "שכן", "מומו", "ניכר"]) ∧
    (fortioriHolds true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 33).take 5 = ["מן", "הבהמה", "להוציא", "רובע", "ונרבע"]) ∧
    (fortioriHolds true false = false ∧ fortioriHolds false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ConspicuousBlemishRefutation
