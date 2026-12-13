import VerifiedTalmud.Catalog
/-! 55b:13. Use positive day numbers in this narrative about Rava. This describes the reported practice. Count the days after the first through the last day of an episode, including that final day. This does not count actual announcements. -/
namespace Talmud.RavaAnnouncementDays
open Catalog

def words : List String := ["פתח", "אידך", "ואמר", "האי", "מאן", "דחליש", "יומא", "קמא", "לא", "לגלי", "כי", "היכי", "דלא", "לתרע", "מזליה", "מכאן", "ואילך", "לגלי", "כי", "הא", "דרבא", "כי", "הוה", "חליש", "יומא", "קמא", "לא", "מגלי", "מכאן", "ואילך", "א\"ל", "לשמעיה", "פוק", "אכריז", "רבא", "חלש", "מאן", "דרחים", "לי", "לבעי", "עלי", "רחמי", "ומאן", "דסני", "לי", "לחדי", "לי", "וכתיב", "(משלי", "כד,", "יז)", "בנפול", "אויבך", "אל", "תשמח", "ובכשלו", "אל", "יגל", "לבך", "פן", "יראה", "ה'", "ורע", "בעיניו", "והשיב", "מעליו", "אפו"]

def announce (day : Nat) := 1 < day

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 34).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["יומא", "קמא", "לא", "לגלי"] ∧
     (words.drop 15).take 3 = ["מכאן", "ואילך", "לגלי"]) ∧
    (0 < d → ((¬ announce d ∧ announce (d+1)) ↔ d = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold announce
  omega

theorem consequence (last n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 7 = ["כי", "הוה", "חליש", "יומא", "קמא", "לא", "מגלי"] ∧
     (words.drop 32).take 4 = ["פוק", "אכריז", "רבא", "חלש"]) ∧
    (0 < last → ((announce last ∧ last - 1 = n) ↔ (0 < n ∧ last = n+1))) := by
  refine ⟨by decide, ?_⟩
  unfold announce
  omega

end Talmud.RavaAnnouncementDays
