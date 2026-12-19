import VerifiedTalmud.Catalog
/-! 63a:1, 63a:2–3. Rabbi Eliezer and Reish Lakish cite different verses in the discussion. In this mishnah’s case, knowledge of impurity before shaving undoes the count regardless of visibility. Contrast a corpse floating at the mouth of the cave with one embedded in the floor. In the latter case distinguish one cooling off from one seeking purification after corpse contact. -/
namespace Talmud.ShavingAndSubmergedRemains
open Catalog

def paragraph1 : List String := ["מתני׳", "נזיר", "שגילח", "ונודע", "לו", "שהוא", "טמא", "אם", "טומאה", "ידועה", "סותר", "ואם", "טומאת", "תהום", "אינו", "סותר", "אם", "עד", "שלא", "גילח", "בין", "כך", "ובין", "כך", "סותר"]
def paragraph2 : List String := ["כיצד", "ירד", "לטבול", "במערה", "ונמצא", "מת", "צף", "על", "פי", "המערה", "טמא", "נמצא", "משוקע", "בקרקע", "המערה"]
def paragraph3 : List String := ["ירד", "להקר", "טהור", "ליטהר", "מטומאת", "מת", "טמא", "שחזקת", "טמא", "טמא", "וחזקת", "טהור", "טהור", "שרגלים", "לדבר:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context63ap4 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "ר\"א", "דאמר", "קרא", "(במדבר", "ו,", "ט)", "וכי", "ימות", "מת", "עליו", "בפתע", "פתאום", "עליו", "במחוורת", "לו"]
def context63ap5 : List String := ["ריש", "לקיש", "אמר", "אמר", "קרא", "(במדבר", "ט,", "י)", "כי", "יהיה", "טמא", "לנפש", "או", "בדרך", "רחוקה", "כי", "דרך", "מה", "דרך", "בגלוי", "אף", "כל", "בגלוי"]
def losesDays (shaved known : Bool) := !shaved || known
def impure (floating prior : Bool) := floating || prior
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context63ap4.drop 4).take 2 = ["אמר", "ר\"א"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context63ap5.drop 0).take 3 = ["ריש", "לקיש", "אמר"]) else
  false

theorem whenDiscovered (shaved known : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 9 = ["אם", "עד", "שלא", "גילח", "בין", "כך", "ובין", "כך", "סותר"]) ∧
    (losesDays shaved known = false ↔ shaved = true ∧ known = false) := by
  refine ⟨by decide, ?_⟩
  cases shaved <;> cases known <;> decide

theorem presumedState (prior : Bool) :
    ((words.drop 29).take 7 = ["ונמצא", "מת", "צף", "על", "פי", "המערה", "טמא"] ∧
     (words.drop 47).take 6 = ["שחזקת", "טמא", "טמא", "וחזקת", "טהור", "טהור"]) ∧
    (impure false prior = prior ∧ impure true prior = true) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

end Talmud.ShavingAndSubmergedRemains
