import VerifiedTalmud.Catalog
/-! 91a:4–5. The flags mark a Jewish prison and a place inside the wall of Beit Pagei. The first limit is reported in Rabbi Yoḥanan’s name, the second is Rav Ḥisda’s. Inside the wall the lamb can be brought to him, so the first flag does not matter. -/
namespace Talmud.PrisonerAndThePaschalLamb
open Catalog

def paragraph4 : List String := ["גמ׳", "אמר", "רבה", "בר", "הונא", "א\"ר", "יוחנן", "לא", "שנו", "אלא", "בית", "האסורין", "דעכו\"ם", "אבל", "בית", "האסורין", "דישראל", "שוחטין", "בפני", "עצמו", "כיון", "דאבטחינהו", "מפיק", "ליה", "דכתיב", "(צפניה", "ג,", "יג)", "שארית", "ישראל", "לא", "יעשו", "עולה", "ולא", "ידברו", "כזב"]
def paragraph5 : List String := ["אמר", "רב", "חסדא", "הא", "דאמרת", "בית", "האסורין", "דעכו\"ם", "לא", "אמרן", "אלא", "חוץ", "לחומת", "בית", "פאגי", "אבל", "לפנים", "מחומת", "בית", "פאגי", "שוחטין", "עליו", "בפני", "עצמו", "מ\"ט", "אפשר", "דאמטו", "ליה", "ואכיל", "ליה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev aloneForHim (jewishPrison insideBeitPagei : Bool) := jewishPrison || insideBeitPagei

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 2).take 3 = ["רבה", "בר", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["יוחנן", "לא", "שנו"]) else
  if p = «rav-chisda» then decide ((words.drop 37).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (j i : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 7 = ["אבל", "בית", "האסורין", "דישראל", "שוחטין", "בפני", "עצמו"]) ∧
    (aloneForHim j i = false ↔ j = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases i <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 51).take 9 = ["אבל", "לפנים", "מחומת", "בית", "פאגי", "שוחטין", "עליו", "בפני", "עצמו"]) ∧
    (aloneForHim j true = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.PrisonerAndThePaschalLamb
