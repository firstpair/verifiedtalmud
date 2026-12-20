import VerifiedTalmud.Catalog
/-! 26b:10. Read each direction as an implication. They jointly rule out the single case where both occur and still permit the logical possibility of neither. For consecutive Festival and Shabbat days take the two directions in the next line. Exactly one signal occurs. Rabbi Dosa’s phrasing of separation and Rav Yehuda’s account of the sound supply detail within each branch. -/
namespace Talmud.BlastAndSeparation
open Catalog

def words : List String := ["מתני׳", "כל", "מקום", "שיש", "תקיעה", "אין", "הבדלה", "וכל", "מקום", "שיש", "הבדלה", "אין", "תקיעה"]
def context26bp12 : List String := ["כיצד", "מבדילין", "המבדיל", "בין", "קודש", "לקודש", "ר'", "דוסא", "אומר", "בין", "קודש", "חמור", "לקודש", "הקל:"]
def context26bp13 : List String := ["גמ׳", "היכי", "תוקע", "אמר", "רב", "יהודה", "תוקע", "ומריע", "מתוך", "תקיעה", "ורב", "אסי", "אמר", "תוקע", "ומריע", "בנשימה", "אחת", "אתקין", "רב", "אסי", "בהוצל", "כשמעתיה"]
def context26bp11 : List String := ["יו\"ט", "שחל", "להיות", "בע\"ש", "תוקעין", "ולא", "מבדילין", "במ\"ש", "מבדילין", "ולא", "תוקעין"]


def law (blast havdala : Bool) := (blast = true → havdala = false) ∧ (havdala = true → blast = false)
def transition (enterShabbat : Bool) := (enterShabbat, !enterShabbat)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((context26bp12.drop 7).take 1 = ["דוסא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context26bp13.drop 4).take 2 = ["רב", "יהודה"]) else
  false

theorem exclusion (b h : Bool) :
    ((words.drop 1).take 6 = ["כל", "מקום", "שיש", "תקיעה", "אין", "הבדלה"]) ∧
    ((law b h ↔ ¬(b = true ∧ h = true)) ∧ law false false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> simp [law]

theorem examples (s : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context26bp11.drop 4).take 7 = ["תוקעין", "ולא", "מבדילין", "במ\"ש", "מבדילין", "ולא", "תוקעין"] ∧
     (words.drop 7).take 6 = ["וכל", "מקום", "שיש", "הבדלה", "אין", "תקיעה"]) ∧
    (law (transition s).1 (transition s).2 ∧ (transition s).1 ≠ (transition s).2 ∧ transition (!s) = (transition s).swap) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [law, transition]

end Talmud.BlastAndSeparation
