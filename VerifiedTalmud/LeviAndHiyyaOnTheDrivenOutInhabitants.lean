import VerifiedTalmud.Catalog
/-! 11a:13–14. Numbers 33:55 (Rabbi Levi) and 33:56 (Rabbi Ḥiyya) as the Hebrew cites them; the function returns the Sage who opened with each verse. Rabbi Ḥiyya is taken to be the Tanna rabbi-chiyya, the usual referent of plain רבי חייא in the Bavli. Rabbi Ḥiyya opens with the verse that immediately follows Rabbi Levi’s: what God thought to do to the nations He would do to Israel if they did not drive them out. -/
namespace Talmud.LeviAndHiyyaOnTheDrivenOutInhabitants
open Catalog

def paragraph13 : List String := ["רבי", "לוי", "אמר", "מהכא", "(במדבר", "לג,", "נה)", "ואם", "לא", "תורישו", "את", "יושבי", "הארץ"]
def paragraph14 : List String := ["רבי", "חייא", "אמר", "מהכא", "(במדבר", "לג,", "נו)", "והיה", "כאשר", "דמיתי", "לעשות", "להם", "אעשה", "לכם"]

def words : List String := paragraph13 ++ paragraph14
abbrev leviVerse : Nat := 55
abbrev hiyyaVerse : Nat := 56
abbrev introducer (verse : Nat) : Person := if verse = 55 then «rabbi-levi» else «rabbi-chiyya»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 0).take 2 = ["רבי", "לוי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 13).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 4 = ["רבי", "לוי", "אמר", "מהכא"]) ∧
    (introducer leviVerse = «rabbi-levi» ∧ introducer hiyyaVerse = «rabbi-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 13).take 4 = ["רבי", "חייא", "אמר", "מהכא"]) ∧
    (hiyyaVerse = leviVerse + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviAndHiyyaOnTheDrivenOutInhabitants
