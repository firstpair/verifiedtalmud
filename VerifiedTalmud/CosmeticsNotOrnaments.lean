import VerifiedTalmud.Catalog
/-! 42b:20. The flags mark an ornament and a cosmetic preparation. The Gemara rejects the literal reading. Rav’s report about the daughters of Israel then illustrates the cosmetics. -/
namespace Talmud.CosmeticsNotOrnaments
open Catalog

def words : List String := ["רבי", "אליעזר", "אומר", "אף", "תכשיטי", "נשים", "וכו':", "תכשיטי", "נשים", "סלקא", "דעתך", "אלא", "אימא", "אף", "טיפולי", "נשים", "דאמר", "רב", "יהודה", "אמר", "רב", "בנות", "ישראל"]

abbrev included (ornament cosmetic : Bool) := cosmetic

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 18).take 3 = ["יהודה", "אמר", "רב"]) else
  false

theorem textualCase (o c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 5 = ["אלא", "אימא", "אף", "טיפולי", "נשים"]) ∧
    (included o c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["תכשיטי", "נשים", "סלקא", "דעתך"]) ∧
    (included o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.CosmeticsNotOrnaments
