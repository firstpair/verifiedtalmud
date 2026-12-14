import VerifiedTalmud.Catalog
/-! 33b:5. View 0 is Rabbi Yehuda, 1 the Rabbis, 2 Rabbi Shimon; the flag marks a bloodletting that causes a blemish. Rabbi Yehuda forbids it even if the animal will die. The Rabbis permit it if it causes no blemish; Rabbi Shimon, written ר"ש in this mishna and taken as Rabbi Shimon bar Yoḥai, permits it even with a blemish. -/
namespace Talmud.BloodlettingAFirstborn
open Catalog

def words : List String := ["מתני׳", "בכור", "שאחזו", "דם", "אפי'", "מת", "אין", "מקיזין", "לו", "דם", "דברי", "רבי", "יהודה", "וחכ\"א", "יקיז", "ובלבד", "שלא", "יעשה", "בו", "מום", "ואם", "עשה", "בו", "מום", "הרי", "זה", "לא", "ישחט", "עליו", "ר\"ש", "אומר", "יקיז", "אע\"פ", "שהוא", "עושה", "בו", "מום:"]

abbrev mayLet (view : Nat) (blemishes : Bool) : Bool := if view = 0 then false else if view = 1 then !blemishes else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 7 = ["אין", "מקיזין", "לו", "דם", "דברי", "רבי", "יהודה"]) ∧
    (mayLet 0 b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 6 = ["יקיז", "ובלבד", "שלא", "יעשה", "בו", "מום"]) ∧
    (mayLet 1 b = !b ∧ mayLet 2 b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BloodlettingAFirstborn
