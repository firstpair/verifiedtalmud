import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:10–11. The baraita lists Jedaiah, Harim, Pashḥur and Immer as the four returning priestly watches. Check the four distinct catalog references and the absence of Joiarib. Six shares for each of the four named watches account for all twenty-four shares. -/
namespace Talmud.FourWatchesFromExile
open Catalog

def paragraph10 : List String := ["הכי", "נמי", "מסתברא", "דאי", "לא", "תימא", "הכי", "משמרתו", "של", "יהויריב", "בשניה", "מי", "הואי"]
def paragraph11 : List String := ["והתניא", "ארבע", "משמרות", "עלו", "מן", "הגולה", "ידעיה", "וחרים", "פשחור", "ואימר", "עמדו", "נביאים", "שביניהם", "וחלקום", "לכ\"ד", "משמרות", "בללום", "ונתנום", "בקלפי", "בא", "ידעיה", "ונטל", "חלקו", "וחלק", "חביריו", "שש"]

def words : List String := paragraph10 ++ paragraph11
abbrev returned : List Person := [«watch-of-jedaiah», «watch-of-harim», «watch-of-pashhur», «watch-of-immer»]
abbrev shares (watches each : Nat) : Nat := watches * each

def inPassage (p : Person) : Bool :=
  if p = «yehoyariv» then decide ((words.drop 9).take 1 = ["יהויריב"]) else
  if p = «watch-of-jedaiah» then decide ((words.drop 19).take 1 = ["ידעיה"]) else
  if p = «watch-of-harim» then decide ((words.drop 20).take 1 = ["וחרים"]) else
  if p = «watch-of-pashhur» then decide ((words.drop 21).take 1 = ["פשחור"]) else
  if p = «watch-of-immer» then decide ((words.drop 22).take 1 = ["ואימר"]) else
  false

theorem textualCase  :
    (inPassage «watch-of-jedaiah» = true ∧
     inPassage «watch-of-harim» = true ∧
     inPassage «watch-of-pashhur» = true ∧
     inPassage «watch-of-immer» = true ∧
     inPassage «yehoyariv» = true ∧
     (words.drop 7).take 6 = ["משמרתו", "של", "יהויריב", "בשניה", "מי", "הואי"]) ∧
    («yehoyariv» ∉ returned ∧ returned.Nodup ∧ returned.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «watch-of-jedaiah» = true ∧
     inPassage «watch-of-harim» = true ∧
     inPassage «watch-of-pashhur» = true ∧
     inPassage «watch-of-immer» = true ∧
     inPassage «yehoyariv» = true ∧
     (words.drop 14).take 5 = ["ארבע", "משמרות", "עלו", "מן", "הגולה"]) ∧
    (shares returned.length 6 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourWatchesFromExile
