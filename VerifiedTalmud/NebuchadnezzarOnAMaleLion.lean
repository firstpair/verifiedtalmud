import VerifiedTalmud.Catalog
/-! 150a:2. He rode a male lion and tied a serpent to its head: two beasts, fulfilling “the beasts of the field I have given him to serve him”. The flag marks the source of the saying. Rav Yehuda reports it in the name of Rav Yirmeya bar Abba. -/
namespace Talmud.NebuchadnezzarOnAMaleLion
open Catalog

def words : List String := ["(דניאל", "ד,", "לג)", "ורבו", "יתירה", "הוספת", "לי", "אמר", "רב", "יהודה", "אמר", "רב", "ירמיה", "בר", "אבא", "מלמד", "שרכב", "על", "ארי", "זכר", "וקשר", "תנין", "בראשו", "לקיים", "מה", "שנא'", "(ירמיהו", "כז,", "ו)", "וגם", "את", "חית", "השדה", "נתתי", "לו", "לעבדו:"]

abbrev beastsRidden (lion serpent : Nat) : Nat := lion + serpent
abbrev reportedBy (direct : Bool) : Person := if direct then «rav-yirmeyah-b-abba» else «rav-yehudah-b-yechezkel»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 11).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (l s : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 16).take 7 = ["שרכב", "על", "ארי", "זכר", "וקשר", "תנין", "בראשו"]) ∧
    (l = 1 → s = 1 → beastsRidden l s = 2) := by
  refine ⟨by decide, ?_⟩
  unfold beastsRidden
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 7).take 9 = ["אמר", "רב", "יהודה", "אמר", "רב", "ירמיה", "בר", "אבא", "מלמד"]) ∧
    (reportedBy true = «rav-yirmeyah-b-abba» ∧ reportedBy false = «rav-yehudah-b-yechezkel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NebuchadnezzarOnAMaleLion
