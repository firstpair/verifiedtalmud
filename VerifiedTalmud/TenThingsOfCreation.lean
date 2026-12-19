import VerifiedTalmud.Catalog
/-! 12a:14. Founded the earth. Mountains. -/
namespace Talmud.TenThingsOfCreation
open Catalog

def words : List String := ["בחכמה", "ובתבונה", "דכתיב", "(משלי", "ג,", "יט)", "ה'", "בחכמה", "יסד", "ארץ", "כונן", "שמים", "בתבונה", "בדעת", "דכתיב", "(משלי", "ג,", "כ)", "בדעתו", "תהומות", "נבקעו", "בכח", "וגבורה", "דכתיב", "(תהלים", "סה,", "ז)", "מכין", "הרים", "בכחו", "נאזר", "בגבורה", "בגערה", "דכתיב", "(איוב", "כו,", "יא)", "עמודי", "שמים", "ירופפו", "ויתמהו", "מגערתו", "בצדק", "ומשפט", "דכתיב", "(תהלים", "פט,", "טו)", "צדק", "ומשפט", "מכון", "כסאך", "בחסד", "ורחמים", "דכתיב", "(תהלים", "כה,", "ו)", "זכר", "רחמיך", "ה'", "וחסדיך", "כי", "מעולם", "המה"]

abbrev wisdom4684 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 4 = ["ה'", "בחכמה", "יסד", "ארץ"]) ∧
    (wisdom4684 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 5 = ["מכין", "הרים", "בכחו", "נאזר", "בגבורה"]) ∧
    (wisdom4684 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenThingsOfCreation
