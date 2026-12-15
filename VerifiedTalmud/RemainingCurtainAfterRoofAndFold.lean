import VerifiedTalmud.Catalog
/-! 98b:9–10. Use the longitudinal calculation independently of the disputed side coverage. Model the school’s trailing hem image geometrically. Allow Nehemiah’s separate comparison with adjacent curtains. -/
namespace Talmud.RemainingCurtainAfterRoofAndFold
open Catalog

def paragraph9 : List String := ["תניא", "נמי", "הכי", "(שמות", "כו,", "יג)", "והאמה", "מזה", "והאמה", "מזה", "בעודף", "לכסות", "אמה", "של", "אדנים", "דברי", "ר'", "יהודה", "ר'", "נחמיה", "אומר", "לכסות", "אמה", "של", "קרשים", "שדי", "פותייהו", "לאורכיה", "דמשכן", "כמה", "הויא", "מ'", "וארבע", "דל", "תלתין", "לאיגרא", "פשא", "להו", "ארבע", "סרי", "דל", "תרתי", "לכפלא", "דכתיב", "(שמות", "כו,", "ט)", "וכפלת", "את", "היריעה", "הששית", "אל", "מול", "פני", "האהל", "פשא", "להו", "תרתי", "סרי"]
def paragraph10 : List String := ["בשלמא", "לר'", "יהודה", "היינו", "דכתיב", "חצי", "היריעה", "העודפת", "תסרח", "אלא", "לר'", "נחמיה", "מאי", "תסרח", "תסרח", "מחברותיה", "תנא", "דבי", "ר'", "ישמעאל", "למה", "משכן", "דומה", "לאשה", "שמהלכת", "בשוק", "ושפוליה", "מהלכין", "אחריה"]

def words : List String := paragraph9 ++ paragraph10
abbrev rear (total roof fold : Nat) := total - roof - fold
abbrev trails (dropLength wall : Nat) := dropLength - wall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 18).take 2 = ["ר'", "נחמיה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 77).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 14 = ["לכסות", "אמה", "של", "אדנים", "דברי", "ר'", "יהודה", "ר'", "נחמיה", "אומר", "לכסות", "אמה", "של", "קרשים"] ∧
     (words.drop 33).take 10 = ["דל", "תלתין", "לאיגרא", "פשא", "להו", "ארבע", "סרי", "דל", "תרתי", "לכפלא"] ∧
     (words.drop 55).take 4 = ["פשא", "להו", "תרתי", "סרי"]) ∧
    (rear 44 30 0 = 14 ∧ rear 44 30 2 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 68).take 7 = ["אלא", "לר'", "נחמיה", "מאי", "תסרח", "תסרח", "מחברותיה"] ∧
     (words.drop 75).take 7 = ["תנא", "דבי", "ר'", "ישמעאל", "למה", "משכן", "דומה"] ∧
     (words.drop 85).take 3 = ["ושפוליה", "מהלכין", "אחריה"]) ∧
    (0 < trails (rear 44 30 2) h ↔ h < 12) := by
  refine ⟨by decide, ?_⟩
  unfold trails rear; omega

end Talmud.RemainingCurtainAfterRoofAndFold
