import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87b:3. Use the first naming of Jezreel for the child and distinguish Jehu, whose house appears in the explanation. Order the named children by the successive birth reports in Hosea. -/
namespace Talmud.TheThreeNamesInHoseasAccount
open Catalog

def words : List String := ["(הושע", "א,", "ג)", "ותהר", "ותלד", "לו", "בן", "ויאמר", "ה'", "אליו", "קרא", "שמו", "יזרעאל", "כי", "עוד", "מעט", "ופקדתי", "את", "דמי", "יזרעאל", "על", "בית", "יהוא", "והשבתי", "ממלכות", "בית", "ישראל", "ותהר", "עוד", "ותלד", "בת", "ויאמר", "לו", "קרא", "שמה", "לא", "רוחמה", "כי", "לא", "אוסיף", "עוד", "ארחם", "את", "בית", "ישראל", "כי", "נשא", "אשא", "להם", "ותהר", "ותלד", "בן", "ויאמר", "(ה'", "אליו)", "קרא", "שמו", "לא", "עמי", "כי", "אתם", "לא", "עמי", "ואנכי", "לא", "אהיה", "לכם"]

abbrev children := [«jezreel-son-of-hosea», «lo-ruhamah», «lo-ammi»]
abbrev sons := [«jezreel-son-of-hosea», «lo-ammi»]

def inPassage (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((words.drop 0).take 1 = ["(הושע"]) else
  if p = «jezreel-son-of-hosea» then decide ((words.drop 12).take 1 = ["יזרעאל"]) else
  if p = «yehu» then decide ((words.drop 22).take 1 = ["יהוא"]) else
  if p = «lo-ruhamah» then decide ((words.drop 35).take 2 = ["לא", "רוחמה"]) else
  if p = «lo-ammi» then decide ((words.drop 57).take 2 = ["לא", "עמי"]) else
  false

theorem textualCase  :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «jezreel-son-of-hosea» = true ∧
     inPassage «yehu» = true ∧
     inPassage «lo-ruhamah» = true ∧
     inPassage «lo-ammi» = true ∧
     (words.drop 10).take 3 = ["קרא", "שמו", "יזרעאל"] ∧
     (words.drop 20).take 3 = ["על", "בית", "יהוא"] ∧
     (words.drop 33).take 4 = ["קרא", "שמה", "לא", "רוחמה"] ∧
     (words.drop 55).take 4 = ["קרא", "שמו", "לא", "עמי"]) ∧
    (children.length = 3 ∧ children.Nodup ∧ «yehu» ∉ children) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «jezreel-son-of-hosea» = true ∧
     inPassage «yehu» = true ∧
     inPassage «lo-ruhamah» = true ∧
     inPassage «lo-ammi» = true ∧
     (words.drop 27).take 4 = ["ותהר", "עוד", "ותלד", "בת"] ∧
     (words.drop 33).take 4 = ["קרא", "שמה", "לא", "רוחמה"] ∧
     (words.drop 49).take 3 = ["ותהר", "ותלד", "בן"] ∧
     (words.drop 55).take 4 = ["קרא", "שמו", "לא", "עמי"]) ∧
    (children[1]? = some «lo-ruhamah» ∧ children.erase «lo-ruhamah» = sons) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeNamesInHoseasAccount
