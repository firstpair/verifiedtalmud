import VerifiedTalmud.Catalog
/-! 5a:10–11. The triple records permission to rule on ritual law, to judge, and to permit firstborn animals, as Rabbi answers Rabbi Ḥiyya. Only the third permission is withheld. The entries for Rabbi Ḥiyya and Rabbi record that they are not the recipients. -/
namespace Talmud.BabylonianAuthorizations
open Catalog

def paragraph10 : List String := ["מאי", "רשותא", "כי", "הוה", "נחית", "רבה", "בר", "חנה", "לבבל", "אמר", "ליה", "רבי", "חייא", "לרבי", "בן", "אחי", "יורד", "לבבל", "יורה", "יורה", "ידין", "ידין", "יתיר", "בכורות", "יתיר"]
def paragraph11 : List String := ["כי", "הוה", "נחית", "רב", "לבבל", "אמר", "ליה", "רבי", "חייא", "לר'", "בן", "אחותי", "יורד", "לבבל", "יורה", "יורה", "ידין", "ידין", "יתיר", "בכורות", "אל", "יתיר"]

def words : List String := paragraph10 ++ paragraph11
abbrev grant (p : Person) : Bool × Bool × Bool := if p = «rabbah-b-hanah» then (true,true,true) else if p = «rav» then (true,true,false) else (false,false,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-hanah» then decide ((words.drop 5).take 3 = ["רבה", "בר", "חנה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 11).take 2 = ["רבי", "חייא"]) else
  if p = «rav» then decide ((words.drop 27).take 3 = ["נחית", "רב", "לבבל"]) else
  if p = «rabi» then decide ((words.drop 13).take 1 = ["לרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-hanah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 18).take 7 = ["יורה", "יורה", "ידין", "ידין", "יתיר", "בכורות", "יתיר"]) ∧
    (grant «rabbah-b-hanah» = (true,true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-hanah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 43).take 4 = ["יתיר", "בכורות", "אל", "יתיר"]) ∧
    (grant «rav» = (true,true,false) ∧ grant «rav» ≠ grant «rabbah-b-hanah» ∧ grant «rabbi-chiyya» = grant «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabylonianAuthorizations
