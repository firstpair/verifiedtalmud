import VerifiedTalmud.Catalog
/-! 9b:13. The first flag marks a firstborn, the second that it is owned in partnership with others. One may not work a firstborn of one’s own alone; one owned with others one may. Rabbi Shimon is taken as the Tanna Rabbi Shimon bar Yoḥai. The same rule holds for shearing: a firstborn shared with others may be shorn. -/
namespace Talmud.WorkingAndShearingAFirstborn
open Catalog

def words : List String := ["ואיבעית", "אימא", "ר'", "יהודה", "ור'", "שמעון", "בהאי", "קרא", "קמיפלגי", "דתניא", "(דברים", "טו,", "יט)", "לא", "תעבד", "בבכור", "שורך", "אבל", "אתה", "עובד", "בשלך", "ובשל", "אחרים", "ולא", "תגוז", "בכור", "צאנך", "אבל", "אתה", "גוזז", "שלך", "ושל", "אחרים", "דברי", "ר'", "יהודה"]

abbrev forbiddenUse (firstborn partnered : Bool) : Bool := firstborn && !partnered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["ור'", "שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 10 = ["לא", "תעבד", "בבכור", "שורך", "אבל", "אתה", "עובד", "בשלך", "ובשל", "אחרים"]) ∧
    (forbiddenUse true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 10 = ["ולא", "תגוז", "בכור", "צאנך", "אבל", "אתה", "גוזז", "שלך", "ושל", "אחרים"]) ∧
    (forbiddenUse f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WorkingAndShearingAFirstborn
