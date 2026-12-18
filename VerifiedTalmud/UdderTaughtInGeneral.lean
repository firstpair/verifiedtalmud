import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 110a:3–4. Treat the quarter of meat as one of four equal parts. The woman’s question shows the prohibition was unknown there. The flag records the qualifier of a nursing animal. Rabbi Ḥiyya’s formulation drops it. -/
namespace Talmud.UdderTaughtInGeneral
open Catalog

def paragraph3 : List String := ["דרב", "איקלע", "לטטלפוש", "שמעה", "לההיא", "איתתא", "דקאמרה", "לחבירתה", "ריבעא", "דבשרא", "כמה", "חלבא", "בעי", "לבשולי", "אמר", "לא", "גמירי", "דבשר", "בחלב", "אסור", "איעכב", "וקאסר", "להו", "כחלי"]
def paragraph4 : List String := ["רב", "כהנא", "מתני", "הכי", "רבי", "יוסי", "בר", "אבא", "מתני", "אנא", "כחל", "של", "מניקה", "שניתי", "לו", "ומפלפולו", "של", "רבי", "חייא", "שנה", "ליה", "כחל", "סתם"]

def words : List String := paragraph3 ++ paragraph4
abbrev general (qualified : Bool) := !qualified

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["דרב", "איקלע"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 41).take 2 = ["רבי", "חייא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph4.drop 0).take 2 = ["רב", "כהנא"]) else
  if p = «rabbi-yosei-bar-abba-chullin» then decide ((paragraph4.drop 4).take 4 = ["רבי", "יוסי", "בר", "אבא"]) else
  false

theorem textualCase (q : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-yosei-bar-abba-chullin» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 6 = ["ריבעא", "דבשרא", "כמה", "חלבא", "בעי", "לבשולי"]) ∧
    (q = 1 → 4*q = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (q : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-yosei-bar-abba-chullin» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 34).take 5 = ["כחל", "של", "מניקה", "שניתי", "לו"] ∧
     (words.drop 43).take 4 = ["שנה", "ליה", "כחל", "סתם"]) ∧
    (general q = true ↔ q = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.UdderTaughtInGeneral
