import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42a:2–3. The first flag marks the moon’s natural course, the second a change. When it wanes we do not say “the true Judge”; its natural course calls for neither special blessing. Rabbi Asi in the name of Rabbi Yoḥanan. The teller, Rabbi Aḥa bar Ḥanina, is not named: the catalog has no entry spelled so. -/
namespace Talmud.BlessingTheNewMoon
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רב", "אחא", "מדיפתי", "לרבינא", "וליבריך", "הטוב", "והמטיב", "אמר", "ליה", "אטו", "כי", "חסר", "מי", "מברכינן", "דיין", "האמת", "דלבריך", "הטוב", "והמטיב", "וליברכינהו", "לתרוייהו", "כיון", "דהיינו", "אורחיה", "לא", "מברכינן"]
def paragraph3 : List String := ["וא\"ר", "אחא", "בר", "חנינא", "א\"ר", "אסי", "א\"ר", "יוחנן", "כל", "המברך", "על", "החדש", "בזמנו", "כאילו", "מקבל", "פני", "שכינה", "כתיב", "הכא", "(שמות", "יב,", "ב)", "החדש", "הזה", "וכתיב", "התם", "(שמות", "טו,", "ב)", "זה", "אלי", "ואנוהו", "תנא", "דבי", "רבי", "ישמעאל", "אילמלא", "(לא)", "זכו", "ישראל", "אלא", "להקביל", "פני", "אביהן", "שבשמים", "כל", "חדש", "וחדש", "דיים", "אמר", "אביי", "הלכך", "נימרינהו", "מעומד"]

def words : List String := paragraph2 ++ paragraph3
abbrev specialBlessing (natural changed : Bool) : Bool := !natural && changed
abbrev teacherOf (p : Person) : Person := if p = «rabbi-assi» then «rabbi-yochanan-b-napacha» else p

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 2).take 3 = ["רב", "אחא", "מדיפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 5).take 2 = ["לרבינא", "וליבריך"]) else
  if p = «rabbi-assi» then decide ((words.drop 32).take 3 = ["א\"ר", "אסי", "א\"ר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 3 = ["א\"ר", "יוחנן", "כל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 7 = ["אטו", "כי", "חסר", "מי", "מברכינן", "דיין", "האמת"]) ∧
    (specialBlessing true c = false ∧ specialBlessing false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 9 = ["כל", "המברך", "על", "החדש", "בזמנו", "כאילו", "מקבל", "פני", "שכינה"]) ∧
    (teacherOf «rabbi-assi» = «rabbi-yochanan-b-napacha» ∧ teacherOf «rabbi-yochanan-b-napacha» = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingTheNewMoon
