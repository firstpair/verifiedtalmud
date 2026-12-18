import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 86a:14–15. The first flag says the person repented, the second that he repented out of love. Rabbi Ḥama bar Ḥanina says repentance brings healing, citing “I will heal their backsliding”. He is linked to the catalog entry for Rabbi Ḥama son of Rabbi Ḥanina, whose aliases include this form. Repentance out of love heals the backsliding; repentance out of fear leaves them called backsliding; without repentance there is no healing either way. -/
namespace Talmud.RepentanceFromLoveHeals
open Catalog

def paragraph14 : List String := ["א\"ר", "חמא", "(בר)", "חנינא", "גדולה", "תשובה", "שמביאה", "רפאות", "לעולם", "שנא'", "(הושע", "יד,", "ה)", "ארפא", "משובתם", "אוהבם", "נדבה"]
def paragraph15 : List String := ["ר'", "חמא", "(בר)", "חנינא", "רמי", "כתיב", "(ירמיהו", "ג,", "יד)", "שובו", "בנים", "שובבים", "דמעיקרא", "שובבים", "אתם", "וכתיב", "ארפא", "משובותיכם", "לא", "קשיא", "כאן", "מאהבה", "כאן", "מיראה"]

def words : List String := paragraph14 ++ paragraph15
abbrev healed (repented fromLove : Bool) : Bool := repented && fromLove

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 3 = ["חמא", "(בר)", "חנינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((paragraph14.drop 10).take 1 = ["(הושע"]) else
  if p = «jeremiah» then decide ((paragraph15.drop 6).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase  :
    (participant «hoshea-(the-prophet)» = true ∧
     participant «jeremiah» = true) ∧
    ((inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 4).take 5 = ["גדולה", "תשובה", "שמביאה", "רפאות", "לעולם"]) ∧
    (healed true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (participant «hoshea-(the-prophet)» = true ∧
     participant «jeremiah» = true) ∧
    ((inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 37).take 4 = ["כאן", "מאהבה", "כאן", "מיראה"]) ∧
    (healed true false = false ∧ healed false l = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RepentanceFromLoveHeals
