import VerifiedTalmud.Catalog
/-! 80b:3–4. The first flag marks eating the bulk of a large date, the second an eater as large as Og. Abaye: the Sages knew that this bulk settles anyone’s mind, so liability depends only on the bulk, not on the eater. One date-bulk (measure 1) for every food and every eater: fatty meat settles the mind more and vine shoots less, but the bulk that settles it is the same. Rabbi Zeira (rav-zera) objects and Abaye answers. -/
namespace Talmud.DateBulkForOgAndForEveryone
open Catalog

def paragraph3 : List String := ["מתקיף", "לה", "רבי", "זירא", "וכל", "העולם", "כולו", "בככותבת", "ועוג", "מלך", "הבשן", "בככותבת", "א\"ל", "אביי", "קים", "להו", "לרבנן", "דבהכי", "מיתבא", "דעתיה", "בציר", "מהכי", "לא", "מיתבא", "דעתיה", "מיהו", "כולי", "עלמא", "טובא", "ועוג", "מלך", "הבשן", "פורתא"]
def paragraph4 : List String := ["מתקיף", "לה", "רבי", "זירא", "בשר", "שמן", "בככותבת", "ולולבי", "גפנים", "בככותבת", "א\"ל", "אביי", "קים", "להו", "לרבנן", "דבהכי", "מיתבא", "דעתיה", "בציר", "מהכי", "לא", "מיתבא", "דעתיה", "מיהו", "בשר", "שמן", "טובא", "לולבי", "גפנים", "פורתא"]

def words : List String := paragraph3 ++ paragraph4
abbrev liable (ateDateBulk giant : Bool) : Bool := ateDateBulk
abbrev measure (eater : Nat) : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רבי", "זירא"]) else
  if p = «abaye» then decide ((words.drop 12).take 2 = ["א\"ל", "אביי"]) else
  if p = «og» then decide ((words.drop 8).take 3 = ["ועוג", "מלך", "הבשן"]) else
  false

theorem textualCase (d g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «og» = true ∧
     (words.drop 4).take 8 = ["וכל", "העולם", "כולו", "בככותבת", "ועוג", "מלך", "הבשן", "בככותבת"]) ∧
    (liable d g = liable d (!g) ∧ (liable d g = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «og» = true ∧
     (words.drop 56).take 7 = ["מיהו", "בשר", "שמן", "טובא", "לולבי", "גפנים", "פורתא"]) ∧
    (measure 0 = measure 1 ∧ measure 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DateBulkForOgAndForEveryone
