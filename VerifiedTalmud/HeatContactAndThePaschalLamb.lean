import VerifiedTalmud.Catalog
/-! 75b:10–12. Compare peeling after contact, removing the affected spot, scooping flour, dealing with teruma oil, and not billing for second-tithe oil in Jerusalem. Only teruma for a non-priest group changes between rinsing and peeling. In the ensuing discussion Rav gives priority to the upper food and Shmuel to the lower. Test the general hot versus cold classification before further qualifications on surface contact. -/
namespace Talmud.HeatContactAndThePaschalLamb
open Catalog

def paragraph10 : List String := ["מתני׳", "נגע", "בחרסו", "של", "תנור", "יקלוף", "את", "מקומו", "נטף", "מרוטבו", "על", "החרס", "וחזר", "אליו", "יטול", "את", "מקומו", "נטף", "מרוטבו", "על", "הסולת", "יקמוץ", "את", "מקומו"]
def paragraph11 : List String := ["סכו", "בשמן", "תרומה", "אם", "חבורת", "כהנים", "יאכלו", "אם", "של", "ישראל", "אם", "חי", "הוא", "ידיחנו", "ואם", "צלי", "הוא", "יקלוף", "את", "החיצון", "סכו", "בשמן", "של", "מעשר", "שני", "לא", "יעשנו", "דמים", "על", "בני", "חבורה", "שאין", "פודין", "מעשר", "שני", "בירושלים:"]
def paragraph12 : List String := ["גמ׳", "איתמר", "חם", "לתוך", "חם", "דברי", "הכל"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
def context76ap1 : List String := ["אסור", "צונן", "לתוך", "צונן", "דברי", "הכל", "מותר", "חם", "לתוך", "צונן", "וצונן", "לתוך", "חם", "רב", "אמר", "עילאה", "גבר", "ושמואל", "אמר", "תתאה", "גבר"]
inductive Contact where
  | oven | returned | flour | teruma | tithe
  deriving DecidableEq
inductive Remedy where
  | peel | remove | scoop | rinse | eat | noCharge
  deriving DecidableEq
def response (priest roasted : Bool) : Contact → Remedy
  | .oven => .peel
  | .returned => .remove
  | .flour => .scoop
  | .teruma => if priest then .eat else if roasted then .peel else .rinse
  | .tithe => .noCharge
def spreads (upperWins upperHot lowerHot : Bool) := if upperWins then upperHot else lowerHot
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context76ap1.drop 13).take 4 = ["רב", "אמר", "עילאה", "גבר"]) else
  if p = «shmuel-(amora)» then decide ((context76ap1.drop 17).take 4 = ["ושמואל", "אמר", "תתאה", "גבר"]) else
  false

theorem textualCase (c : Contact) (p : Bool) :
    ((words.drop 1).take 7 = ["נגע", "בחרסו", "של", "תנור", "יקלוף", "את", "מקומו"] ∧
     (words.drop 8).take 9 = ["נטף", "מרוטבו", "על", "החרס", "וחזר", "אליו", "יטול", "את", "מקומו"] ∧
     (words.drop 17).take 7 = ["נטף", "מרוטבו", "על", "הסולת", "יקמוץ", "את", "מקומו"] ∧
     (words.drop 27).take 4 = ["אם", "חבורת", "כהנים", "יאכלו"] ∧
     (words.drop 34).take 10 = ["אם", "חי", "הוא", "ידיחנו", "ואם", "צלי", "הוא", "יקלוף", "את", "החיצון"] ∧
     (words.drop 49).take 6 = ["לא", "יעשנו", "דמים", "על", "בני", "חבורה"]) ∧
    ((response p false c ≠ response p true c ↔ p = false ∧ c = .teruma) ∧ (response p true c = .peel ↔ c = .oven ∨ c = .teruma ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (hi lo : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 62).take 5 = ["חם", "לתוך", "חם", "דברי", "הכל"]) ∧
    (((context76ap1.drop 0).take 7 = ["אסור", "צונן", "לתוך", "צונן", "דברי", "הכל", "מותר"]) ∧ (spreads true hi lo ≠ spreads false hi lo ↔ hi ≠ lo)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases hi <;> cases lo <;> decide

end Talmud.HeatContactAndThePaschalLamb
