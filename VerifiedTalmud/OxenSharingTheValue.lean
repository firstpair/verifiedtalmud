import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:6–7. p counts claimants. Rabbi Shimon (bar Yoḥai, plain in the mishna): an ox worth two hundred gored one worth two hundred and the carcass is worthless; the two each take a hundred. Same count. The last victim takes a hundred; the earlier hundred is split, fifty zuz each. -/
namespace Talmud.OxenSharingTheValue
open Catalog

def paragraph6 : List String := ["במאי", "אוקימתא", "כר'", "ישמעאל", "אי", "הכי", "אימא", "סיפא", "ר'", "שמעון", "אומר", "שור", "שוה", "מאתים", "שנגח", "שור", "שוה", "מאתים", "ואין", "הנבלה", "יפה", "כלום", "זה", "נוטל", "מנה", "וזה", "נוטל", "מנה"]
def paragraph7 : List String := ["חזר", "ונגח", "שור", "אחר", "שוה", "מאתים", "האחרון", "נוטל", "מנה", "ושלפניו", "זה", "נוטל", "חמשים", "זוז", "וזה", "נוטל", "חמשים", "זוז", "חזר", "ונגח", "שור", "שוה", "מאתים", "האחרון", "נוטל", "מנה", "ושלפניו", "נוטל", "חמשים", "זוז", "ושנים", "הראשונים", "דינר", "זהב"]

def words : List String := paragraph6 ++ paragraph7
abbrev share (total parties : Nat) : Nat := total / parties

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 2 = ["ר'", "שמעון"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((paragraph6.drop 2).take 2 = ["כר'", "ישמעאל"]) else
  false

theorem textualCase (p : Nat) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 6 = ["זה", "נוטל", "מנה", "וזה", "נוטל", "מנה"]) ∧
    (p = 2 → share 200 p = 100)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (p : Nat) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 9 = ["ושלפניו", "זה", "נוטל", "חמשים", "זוז", "וזה", "נוטל", "חמשים", "זוז"]) ∧
    (p = 2 → share 100 p = 50)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.OxenSharingTheValue
