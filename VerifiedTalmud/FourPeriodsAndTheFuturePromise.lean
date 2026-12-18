import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:12. Use the Hebrew sequence, retaining Persians in the fourth position where the aligned English reads Romans. Preserve the collective designations and the separate mention of Mattithiah. Test the closing clause for its future marker and for absence of the appointment formula repeated in the earlier clauses. -/
namespace Talmud.FourPeriodsAndTheFuturePromise
open Catalog

def words : List String := ["במתניתא", "תנא", "לא", "מאסתים", "בימי", "כשדים", "שהעמדתי", "להם", "דניאל", "חנניה", "מישאל", "ועזריה", "ולא", "געלתים", "בימי", "יוונים", "שהעמדתי", "להם", "שמעון", "הצדיק", "וחשמונאי", "ובניו", "ומתתיה", "כה\"ג", "לכלותם", "בימי", "המן", "שהעמדתי", "להם", "מרדכי", "ואסתר", "להפר", "בריתי", "אתם", "בימי", "פרסיים", "שהעמדתי", "להם", "של", "בית", "רבי", "וחכמי", "דורות", "כי", "אני", "ה'", "אלהיהם", "לעתיד", "לבוא", "שאין", "כל", "אומה", "ולשון", "יכולה", "לשלוט", "בהם"]

abbrev periods := (words.splitOnP (· == "בימי")).drop 1
abbrev headings := periods.filterMap List.head?
abbrev appointed := words.filter (· == "שהעמדתי")
abbrev ending := words.drop 43

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 8).take 1 = ["דניאל"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 9).take 3 = ["חנניה", "מישאל", "ועזריה"]) else
  if p = «shimon-hatzaddik» then decide ((words.drop 18).take 2 = ["שמעון", "הצדיק"]) else
  if p = «hasmonean-and-his-sons» then decide ((words.drop 20).take 2 = ["וחשמונאי", "ובניו"]) else
  if p = «matatyahu» then decide ((words.drop 22).take 1 = ["ומתתיה"]) else
  if p = «haman» then decide ((words.drop 26).take 1 = ["המן"]) else
  if p = «mordekhai» then decide ((words.drop 29).take 1 = ["מרדכי"]) else
  if p = «esther» then decide ((words.drop 30).take 1 = ["ואסתר"]) else
  if p = «rabi» then decide ((words.drop 40).take 1 = ["רבי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hananiah-of-daniel» then decide ((words.drop 9).take 1 = ["חנניה"]) else
  if p = «mishael-of-daniel» then decide ((words.drop 10).take 1 = ["מישאל"]) else
  if p = «azariah-of-daniel» then decide ((words.drop 11).take 1 = ["ועזריה"]) else
  false

theorem textualCase  :
    (participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «azariah-of-daniel» = true) ∧
    ((inPassage «daniel» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «shimon-hatzaddik» = true ∧
     inPassage «hasmonean-and-his-sons» = true ∧
     inPassage «matatyahu» = true ∧
     inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «esther» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 8 = ["בימי", "כשדים", "שהעמדתי", "להם", "דניאל", "חנניה", "מישאל", "ועזריה"] ∧
     (words.drop 14).take 10 = ["בימי", "יוונים", "שהעמדתי", "להם", "שמעון", "הצדיק", "וחשמונאי", "ובניו", "ומתתיה", "כה\"ג"] ∧
     (words.drop 25).take 6 = ["בימי", "המן", "שהעמדתי", "להם", "מרדכי", "ואסתר"] ∧
     (words.drop 34).take 7 = ["בימי", "פרסיים", "שהעמדתי", "להם", "של", "בית", "רבי"]) ∧
    (headings = ["כשדים","יוונים","המן","פרסיים"] ∧ appointed.length = headings.length)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «azariah-of-daniel» = true) ∧
    ((inPassage «daniel» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «shimon-hatzaddik» = true ∧
     inPassage «hasmonean-and-his-sons» = true ∧
     inPassage «matatyahu» = true ∧
     inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «esther» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 43).take 6 = ["כי", "אני", "ה'", "אלהיהם", "לעתיד", "לבוא"] ∧
     (words.drop 49).take 7 = ["שאין", "כל", "אומה", "ולשון", "יכולה", "לשלוט", "בהם"]) ∧
    ((ending.drop 4).take 2 = ["לעתיד","לבוא"] ∧ "שהעמדתי" ∉ ending)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourPeriodsAndTheFuturePromise
