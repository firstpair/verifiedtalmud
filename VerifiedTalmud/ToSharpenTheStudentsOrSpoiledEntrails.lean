import VerifiedTalmud.Catalog
/-! 59b:7–8. The first flag says the objection was made only to sharpen the students; the second that a practical harm, the spoiling of the entrails, follows from delay. Rav Yehuda, in Shmuel’s name, says the objection was only an exercise, so it stands only if a practical harm exists. Rav Naḥman asks what Rabbi Yehoshua would do with the entrails so that they do not spoil, so with that harm the objection stands whatever its purpose. -/
namespace Talmud.ToSharpenTheStudentsOrSpoiledEntrails
open Catalog

def paragraph7 : List String := ["גמ׳", "ולייתי", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "אמר", "ר'", "יהושע", "אלא", "לחדד", "בה", "את", "התלמידים"]
def paragraph8 : List String := ["אמר", "רב", "נחמן", "מאי", "ליעביד", "ליה", "רבי", "יהושע", "לדקיה", "דלא", "ליסרו:"]

def words : List String := paragraph7 ++ paragraph8
abbrev objectionStands (onlyToSharpen entrailsSpoil : Bool) : Bool := !onlyToSharpen || entrailsSpoil

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 3 = ["אמר", "שמואל", "לא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 4 = ["אמר", "ר'", "יהושע", "אלא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 16).take 4 = ["אמר", "רב", "נחמן", "מאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 9 = ["לא", "אמר", "ר'", "יהושע", "אלא", "לחדד", "בה", "את", "התלמידים"]) ∧
    (objectionStands true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 24).take 3 = ["לדקיה", "דלא", "ליסרו:"]) ∧
    (objectionStands o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ToSharpenTheStudentsOrSpoiledEntrails
