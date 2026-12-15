import VerifiedTalmud.Catalog
/-! 25a:8. The flags mark that the court relies on him and that he testified. One who brings a bill of divorce from overseas and says it was written and signed before him may not marry her, since her release rests on his word. The flags mark Rabbi Yehuda’s view and testimony in the first person singular. Rabbi Yehuda: “I killed him” incriminates the witness, so the wife may not remarry; “we killed him” leaves her free to remarry. The anonymous first clause bars only the witness from marrying her. -/
namespace Talmud.IKilledHimOrWeKilledHim
open Catalog

def words : List String := ["מתני׳", "המביא", "גט", "ממדינת", "הים", "ואמר", "בפני", "נכתב", "ובפני", "נחתם", "לא", "ישא", "את", "אשתו", "מת", "הרגתיו", "הרגנוהו", "לא", "ישא", "את", "אשתו", "רבי", "יהודה", "אומר", "הרגתיו", "לא", "תנשא", "אשתו", "הרגנוהו", "תנשא", "אשתו:"]

abbrev mayMarryHer (reliedOnHim testified : Bool) : Bool := !(reliedOnHim && testified)
abbrev wifeMayRemarry (judahView firstPerson : Bool) : Bool := !(judahView && firstPerson)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 13 = ["המביא", "גט", "ממדינת", "הים", "ואמר", "בפני", "נכתב", "ובפני", "נחתם", "לא", "ישא", "את", "אשתו"]) ∧
    (mayMarryHer true true = false ∧ mayMarryHer false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 7 = ["רבי", "יהודה", "אומר", "הרגתיו", "לא", "תנשא", "אשתו"]) ∧
    (wifeMayRemarry true true = false ∧ wifeMayRemarry true false = true ∧ wifeMayRemarry false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.IKilledHimOrWeKilledHim
