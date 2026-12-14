import VerifiedTalmud.Catalog
/-! 29b:1–2. He forbids a hide whose tear is round, the sign that the heart was torn out for idolatry, and permits one with an elongated tear. The first flag is a pierced hide; the second a round tear. The Rabban Shimon ben Gamliel of the Mishna is taken to be Rabban Shimon ben Gamliel II. Meat entering is permitted and meat coming out is forbidden as offerings to the dead. The first flag is meat on its way in; the second meat that came out. -/
namespace Talmud.HideTornRoundAndMeatLeavingTheIdol
open Catalog

def paragraph1 : List String := ["מתני׳", "אלו", "דברים", "של", "עובדי", "כוכבים", "אסורין", "ואיסורן", "איסור", "הנאה", "היין", "והחומץ", "של", "עובדי", "כוכבים", "שהיה", "מתחלתו", "יין", "וחרס", "הדרייני", "ועורות", "לבובין", "רשב\"ג", "אומר", "בזמן", "שהקרע", "שלו", "עגול", "אסור", "משוך", "מותר"]
def paragraph2 : List String := ["בשר", "הנכנס", "לעבודת", "כוכבים", "מותר", "והיוצא", "אסור", "מפני", "שהוא", "כזבחי", "מתים", "דברי", "ר\"ע", "ההולכין", "לתרפות", "אסור", "לשאת", "ולתת", "עמהן", "והבאין", "מותרין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev hideForbidden (pierced roundTear : Bool) := pierced && roundTear
abbrev meatForbidden (entering cameOut : Bool) := cameOut && !entering

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 22).take 2 = ["רשב\"ג", "אומר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 42).take 2 = ["דברי", "ר\"ע"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 9 = ["רשב\"ג", "אומר", "בזמן", "שהקרע", "שלו", "עגול", "אסור", "משוך", "מותר"]) ∧
    (hideForbidden true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 13 = ["בשר", "הנכנס", "לעבודת", "כוכבים", "מותר", "והיוצא", "אסור", "מפני", "שהוא", "כזבחי", "מתים", "דברי", "ר\"ע"]) ∧
    (meatForbidden e false = false ∧ meatForbidden false true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HideTornRoundAndMeatLeavingTheIdol
