import VerifiedTalmud.Catalog
/-! 21b:2. The flags mark doors and oxen. Rabbi Yehuda says doors were not brought at all, lest a child put out his head over a grave in the depths; they rode on oxen with wide bellies. The first flag marks a stone vessel, the second filling it at the Siloam. Stone vessels do not contract impurity, so the children held stone cups whatever they drew. -/
namespace Talmud.ChildrenRidingOxenToTheSiloam
open Catalog

def words : List String := ["תניא", "כוותיה", "דרבא", "ר'", "יהודה", "אומר", "לא", "היו", "מביאין", "דלתות", "כל", "עיקר", "מפני", "שדעתו", "של", "תינוק", "גסה", "עליו", "שמא", "יוציא", "ראשו", "או", "אחד", "מאבריו", "ויטמא", "בקבר", "התהום", "אלא", "מביאין", "שוורים", "המצרים", "שכריסותיהן", "רחבות", "והתינוקות", "יושבין", "על", "גביהן", "וכוסות", "של", "אבן", "בידיהן", "הגיעו", "לשילוח", "ירדו", "ומלאום", "ועלו", "וישבו", "להן", "על", "גביהן"]

abbrev carriedOn (doors oxen : Bool) := oxen && !doors
abbrev cupUsable (stone _filledAtSiloam : Bool) := stone

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["כוותיה", "דרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["לא", "היו", "מביאין", "דלתות", "כל", "עיקר"]) ∧
    (carriedOn false true = true ∧ carriedOn true o = false ∧ carriedOn false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 4 = ["וכוסות", "של", "אבן", "בידיהן"]) ∧
    (cupUsable true f = true ∧ cupUsable false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ChildrenRidingOxenToTheSiloam
