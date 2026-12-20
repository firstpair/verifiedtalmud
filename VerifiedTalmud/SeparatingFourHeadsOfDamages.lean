import VerifiedTalmud.Catalog
/-! 85b:4, 85b:5–7, 85b:8–9, 85b:15–16. Rav Pappa reports Rava’s reading of the two verb forms alongside Rabbi Yishmael’s school on permission to heal. Hold the other heads fixed and add the treatment expense independently. Use the text’s non-wounding pain, restorative treatment, confinement and insult as four separate examples. Assign a single positive amount and no lasting damage to each. Assume the earlier award already reflects the permanent loss of earning capacity. Using the full former wage during recovery would add the difference over the remaining guard’s wage a second time. For a temporary diminution compare assessment now and at recovery. If the cited case instead involves an irreversible change as the discussion suggests, both valuations agree on it. Consider diminution apart from wages. -/
namespace Talmud.SeparatingFourHeadsOfDamages
open Catalog

def paragraph4 : List String := ["ואכתי", "מבעי", "ליה", "לכדאמרן", "למיתני", "ביה", "קרא", "בריפוי", "א\"כ", "לימא", "קרא", "או", "רפא", "רפא", "או", "ירפא", "ירפא", "מאי", "ורפא", "ירפא", "ש\"מ", "ליתן", "רפואה", "במקום", "נזק"]
def paragraph5 : List String := ["מכלל", "דמשכחת", "להו", "שלא", "במקום", "נזק", "שלא", "במקום", "נזק", "היכי", "משכחת", "להו"]
def paragraph6 : List String := ["צער", "כדקתני", "צער", "כוואו", "בשפוד", "או", "במסמר", "ואפילו", "על", "צפורנו", "מקום", "שאינו", "עושה", "חבורה", "ריפוי", "דהוה", "כאיב", "ליה", "מידי", "וסליק", "ואייתי", "ליה", "סמא", "חריפא", "ואחווריה", "לבישריה", "דצריך", "לאותבי", "ליה", "סמא", "לאנקוטיה", "גוונא", "דבישריה"]
def paragraph7 : List String := ["שבת", "דהדקיה", "באינדרונא", "ובטליה", "בושת", "דרק", "ליה", "באפיה:"]
def paragraph8 : List String := ["שבת", "רואין", "אותו", "כאילו", "הוא", "שומר", "קישואין:", "תנו", "רבנן", "שבת", "רואין", "אותו", "כאילו", "הוא", "שומר", "קישואין", "ואם", "תאמר", "לקתה", "מדת", "הדין", "דכי", "מיתפח", "האי", "גברא", "לאו", "אגרא", "דשומר", "קישואים", "הוא", "שקיל", "אלא", "דלי", "דוולא", "ושקיל", "אגרא", "אי", "נמי", "אזיל", "בשליח", "ושקיל", "אגרא"]
def paragraph9 : List String := ["מדת", "הדין", "לא", "לקתה", "שכבר", "נתן", "לו", "דמי", "ידו", "ודמי", "רגלו"]
def paragraph15 : List String := ["בעי", "רבה", "שבת", "הפוחתתו", "בדמים", "מהו", "היכי", "דמי", "כגון", "שהכהו", "על", "ידו", "וצמתה", "ידו", "וסופה", "לחזור", "מאי", "כיון", "דסופה", "לחזור", "לא", "יהיב", "ליה", "ולא", "מידי", "או", "דלמא", "השתא", "מיהת", "אפחתיה"]
def paragraph16 : List String := ["תא", "שמע", "המכה", "אביו", "ואמו", "ולא", "עשה", "בהן", "חבורה", "והחובל", "בחבירו", "ביום", "הכפורים"]
def context85bp2 : List String := ["רב", "פפא", "משמיה", "דרבא", "אמר", "אמר", "קרא", "ורפא", "ירפא", "ליתן", "רפואה", "במקום", "נזק"]
def context85bp3 : List String := ["האי", "מבעי", "ליה", "לכדתנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "ורפא", "ירפא", "מכאן", "שניתנה", "רשות", "לרופא", "לרפאות", "א\"כ", "נכתוב", "קרא", "ורופא", "ירפא", "ש\"מ", "ליתן", "רפואה", "במקום", "נזק"]
def context86ap1 : List String := ["חייב", "בכולן"]
def context86ap2 : List String := ["האי", "לא", "עשה", "חבורה", "היכי", "דמי", "לאו", "כגון", "שהכהו", "על", "ידו", "וסופו", "לחזור", "וקתני", "חייב", "בכולן"]
def context86ap5 : List String := ["אמרי", "הכא", "במאי", "עסקינן", "כגון", "שסכו", "נשא", "דלא", "הדר"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph15 ++ paragraph16

inductive Event where
  | pain | care | confined | insult
  deriving DecidableEq
def award (damage pain care time shame : Nat) := damage + pain + care + time + shame
def isolated (e : Event) (amount : Nat) :=
  match e with
  | .pain => award 0 amount 0 0 0
  | .care => award 0 0 amount 0 0
  | .confined => award 0 0 0 amount 0
  | .insult => award 0 0 0 0 amount
def indemnity (current : Bool) (temporary : Bool) (loss : Nat) :=
  if current || !temporary then loss else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context85bp2.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((context85bp2.drop 2).take 2 = ["משמיה", "דרבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context85bp3.drop 7).take 4 = ["דתנא", "דבי", "רבי", "ישמעאל"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 131).take 2 = ["בעי", "רבה"]) else
  false

theorem treatment (d p c w h : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 8 = ["מאי", "ורפא", "ירפא", "ש\"מ", "ליתן", "רפואה", "במקום", "נזק"]) ∧
    (award d p c w h - award d p 0 w h = c) := by
  refine ⟨by decide, ?_⟩
  unfold award
  omega

theorem isolatedExamples (e : Event) (amount : Nat) :
    ((words.drop 31).take 6 = ["שלא", "במקום", "נזק", "היכי", "משכחת", "להו"] ∧
     (words.drop 47).take 4 = ["מקום", "שאינו", "עושה", "חבורה"] ∧
     (words.drop 70).take 8 = ["שבת", "דהדקיה", "באינדרונא", "ובטליה", "בושת", "דרק", "ליה", "באפיה:"]) ∧
    (0 < amount → isolated e amount = amount ∧ 0 < isolated e amount) := by
  refine ⟨by decide, ?_⟩
  cases e <;> simp [isolated, award]

theorem wage (guardPay prior limb : Nat) :
    ((words.drop 87).take 7 = ["שבת", "רואין", "אותו", "כאילו", "הוא", "שומר", "קישואין"] ∧
     (words.drop 124).take 7 = ["שכבר", "נתן", "לו", "דמי", "ידו", "ודמי", "רגלו"]) ∧
    (guardPay ≤ prior → award limb 0 0 prior 0 - award limb 0 0 guardPay 0 = prior - guardPay) := by
  refine ⟨by decide, ?_⟩
  unfold award
  omega

theorem temporary (transient : Bool) (loss : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context86ap1.drop 0).take 2 = ["חייב", "בכולן"] ∧
     (context86ap2.drop 6).take 7 = ["לאו", "כגון", "שהכהו", "על", "ידו", "וסופו", "לחזור"] ∧
     (context86ap5.drop 7).take 2 = ["דלא", "הדר"] ∧
     (words.drop 143).take 4 = ["וצמתה", "ידו", "וסופה", "לחזור"] ∧
     (words.drop 163).take 7 = ["המכה", "אביו", "ואמו", "ולא", "עשה", "בהן", "חבורה"]) ∧
    (0 < loss → (indemnity true transient loss ≠ indemnity false transient loss ↔ transient = true)) := by
  refine ⟨by decide, ?_⟩
  cases transient <;> simp [indemnity] <;> omega

end Talmud.SeparatingFourHeadsOfDamages
