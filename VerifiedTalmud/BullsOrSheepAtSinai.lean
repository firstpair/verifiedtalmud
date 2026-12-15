import VerifiedTalmud.Catalog
/-! 52b:7. Whether “bulls” goes with the peace offerings only, or with both kinds; two readings. For Rav Ḥisda it is uncertain, for Isi ben Yehuda it is obvious; he is the catalog’s Isi bar Yehuda. The flags mark the two views. -/
namespace Talmud.BullsOrSheepAtSinai
open Catalog

def words : List String := ["ובדאורייתא", "ליכא", "והא", "איכא", "דבעי", "רב", "חסדא", "(שמות", "כד,", "ה)", "וישלח", "את", "נערי", "בני", "ישראל", "ויעלו", "עולות", "כבשים", "ויזבחו", "זבחים", "שלמים", "פרים", "או", "דילמא", "אידי", "ואידי", "פרים", "לרב", "חסדא", "מספקא", "ליה", "לאיסי", "בן", "יהודה", "פשיטא", "ליה"]

abbrev readings : Nat := 2
abbrev uncertain (hisdaView isiView : Bool) : Bool := hisdaView && !isiView

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 3 = ["דבעי", "רב", "חסדא"]) else
  if p = «issi-b-yehudah» then decide ((words.drop 31).take 3 = ["לאיסי", "בן", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     (words.drop 22).take 5 = ["או", "דילמא", "אידי", "ואידי", "פרים"]) ∧
    (readings = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     (words.drop 31).take 5 = ["לאיסי", "בן", "יהודה", "פשיטא", "ליה"]) ∧
    (uncertain true false = true ∧ uncertain h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BullsOrSheepAtSinai
