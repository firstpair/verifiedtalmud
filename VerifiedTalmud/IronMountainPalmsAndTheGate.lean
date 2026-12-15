import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32b:1–2. The first flag marks that the top of each leaf reaches the base of the next, the second a palm of the Iron Mountain. Abaye reconciles the mishna and the baraita: it is fit when each leaf’s top reaches the next one’s base, otherwise unfit. The tradition, reported by Rabbi Maryon in the name of Rabbi Yehoshua ben Levi or taught by Rabba bar Mari in the name of Rabban Yoḥanan ben Zakkai, places two date palms there with smoke rising between them, the entrance to Gehenna. Rabbi Maryon has no catalog entry and is not named. -/
namespace Talmud.IronMountainPalmsAndTheGate
open Catalog

def paragraph1 : List String := ["ואיכא", "דרמי", "ליה", "מירמא", "תנן", "ציני", "הר", "הברזל", "כשר", "והתניא", "פסולה", "אמר", "אביי", "לא", "קשיא", "כאן", "שראשו", "של", "זה", "מגיע", "לצד", "עיקרו", "של", "זה", "כאן", "שאין", "ראשו", "של", "זה", "מגיע", "לצד", "עיקרו", "של", "זה"]
def paragraph2 : List String := ["אמר", "רבי", "מריון", "אמר", "ר'", "יהושע", "בן", "לוי", "ואמרי", "לה", "תני", "רבה", "בר", "מרי", "משום", "רבן", "יוחנן", "בן", "זכאי", "שתי", "תמרות", "יש", "בגיא", "בן", "הנם", "ועולה", "עשן", "מביניהם", "וזהו", "ששנינו", "ציני", "הר", "הברזל", "כשרות", "וזו", "היא", "פתחה", "של", "גיהנם:"]

def words : List String := paragraph1 ++ paragraph2
abbrev fit (topReachesRoot ironMountain : Bool) : Bool := !ironMountain || topReachesRoot
abbrev datePalms : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 11).take 3 = ["אמר", "אביי", "לא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 38).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 44).take 4 = ["תני", "רבה", "בר", "מרי"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 49).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 15).take 9 = ["כאן", "שראשו", "של", "זה", "מגיע", "לצד", "עיקרו", "של", "זה"]) ∧
    (fit true true = true ∧ fit false true = false ∧ fit r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 53).take 6 = ["שתי", "תמרות", "יש", "בגיא", "בן", "הנם"]) ∧
    (datePalms = 2 ∧ datePalms - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IronMountainPalmsAndTheGate
