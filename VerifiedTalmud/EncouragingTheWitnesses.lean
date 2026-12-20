import VerifiedTalmud.Catalog
/-! 23b:6. Abaye cites hospitality for the favorable reading associated with Isaiah. Against an inference excluding confinement, exhibit a feast together with restricted movement as in the reading linked to Jeremiah. Take the old rule as permitting zero travel beyond the location. For Rabban Gamliel the Elder measure distance in a chosen direction in cubits. -/
namespace Talmud.EncouragingTheWitnesses
open Catalog

def words : List String := ["מתני׳", "חצר", "גדולה", "היתה", "בירושלים", "ובית", "יעזק", "היתה", "נקראת", "ולשם", "כל", "העדים", "מתכנסין", "ובית", "דין", "בודקין", "אותם", "שם", "וסעודות", "גדולות", "עושין", "להם", "בשביל", "שיהו", "רגילין", "לבא"]
def context23bp10 : List String := ["אמר", "אביי", "ת\"ש", "סעודות", "גדולות", "היו", "עושין", "להם", "שם", "כדי", "שיהו", "רגילים", "לבוא", "דלמא", "תרתי", "הוו", "עבדי", "בהו:"]
def context23bp9 : List String := ["גמ׳", "איבעיא", "להו", "בית", "יעזק", "תנן", "או", "בית", "יזק", "תנן", "בית", "יעזק", "תנן", "לישנא", "מעליא", "הוא", "דכתיב", "(ישעיהו", "ה,", "ב)", "ויעזקהו", "ויסקלהו", "או", "דלמא", "בית", "יזק", "תנן", "לישנא", "דצערא", "הוא", "כדכתיב", "(ירמיהו", "מ,", "א)", "והוא", "אסור", "באזיקים"]
def context23bp7 : List String := ["בראשונה", "לא", "היו", "זזין", "משם", "כל", "היום", "התקין", "רבן", "גמליאל", "הזקן", "שיהו", "מהלכין", "אלפים", "אמה", "לכל", "רוח"]


def readingPossible (feast restricted : Bool) := feast && restricted
def permittedWalk (distance : Nat) := decide (distance ≤ 2000)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context23bp10.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «isaiah» then decide ((context23bp9.drop 17).take 3 = ["(ישעיהו", "ה,", "ב)"]) else
  if p = «jeremiah» then decide ((context23bp9.drop 31).take 3 = ["(ירמיהו", "מ,", "א)"]) else
  if p = «rabban-gamliel-hazaken-(i)» then decide ((context23bp7.drop 8).take 3 = ["רבן", "גמליאל", "הזקן"]) else
  false

theorem twoReadings :
    (inPassage «abaye» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 5).take 4 = ["ובית", "יעזק", "היתה", "נקראת"] ∧
     (words.drop 18).take 8 = ["וסעודות", "גדולות", "עושין", "להם", "בשביל", "שיהו", "רגילין", "לבא"]) ∧
    (∃ r, readingPossible true r = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨true,by decide, rfl⟩

theorem movement (d : Nat) :
    (inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     (context23bp7.drop 11).take 6 = ["שיהו", "מהלכין", "אלפים", "אמה", "לכל", "רוח"] ∧
     (words.drop 9).take 9 = ["ולשם", "כל", "העדים", "מתכנסין", "ובית", "דין", "בודקין", "אותם", "שם"]) ∧
    (permittedWalk d ≠ decide (d = 0) ↔ 0 < d ∧ d ≤ 2000) := by
  refine ⟨by decide, ?_⟩
  simp [permittedWalk] <;> omega

end Talmud.EncouragingTheWitnesses
