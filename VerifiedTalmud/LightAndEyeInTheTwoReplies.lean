import VerifiedTalmud.Catalog
/-! 4a:3. The image of light links the lost Torah scholars to work on the Temple. The aligned edition identifies the interlocutors as Herod and Bava ben Buta, unnamed in this paragraph. The eye replaces light as the shared image. Both versions direct the questioner to the same undertaking. -/
namespace Talmud.LightAndEyeInTheTwoReplies
open Catalog

def words : List String := ["אמר", "ליה", "אנא", "הוא", "אי", "הואי", "ידענא", "דזהרי", "רבנן", "כולי", "האי", "לא", "הוה", "קטילנא", "להו", "השתא", "מאי", "תקנתיה", "דההוא", "גברא", "אמר", "ליה", "הוא", "כבה", "אורו", "של", "עולם", "דכתיב", "(משלי", "ו,", "כג)", "כי", "נר", "מצוה", "ותורה", "אור", "ילך", "ויעסוק", "באורו", "של", "עולם", "דכתיב", "(ישעיהו", "ב,", "ב)", "ונהרו", "אליו", "כל", "הגוים", "איכא", "דאמרי", "הכי", "אמר", "ליה", "הוא", "סימא", "עינו", "של", "עולם", "דכתיב", "(במדבר", "טו,", "כד)", "והיה", "אם", "מעיני", "העדה", "ילך", "ויתעסק", "בעינו", "של", "עולם", "דכתיב", "(יחזקאל", "כד,", "כא)", "הנני", "מחלל", "את", "מקדשי", "גאון", "עוזכם", "מחמד", "עיניכם"]

abbrev reply (second : Bool) := (if second then "eye" else "light", "Temple")

theorem textualCase  :
    ((words.drop 22).take 5 = ["הוא", "כבה", "אורו", "של", "עולם"] ∧
     (words.drop 36).take 5 = ["ילך", "ויעסוק", "באורו", "של", "עולם"]) ∧
    (reply false = ("light","Temple")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 54).take 5 = ["הוא", "סימא", "עינו", "של", "עולם"] ∧
     (words.drop 67).take 5 = ["ילך", "ויתעסק", "בעינו", "של", "עולם"]) ∧
    ((reply true).1 = "eye" ∧ (reply true).1 ≠ (reply false).1 ∧ (reply true).2 = (reply false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LightAndEyeInTheTwoReplies
