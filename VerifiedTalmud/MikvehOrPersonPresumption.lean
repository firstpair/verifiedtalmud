import VerifiedTalmud.Catalog
/-! 66b:2–4. A true flag follows the presumption about the ritual bath, as Rabbi Tarfon does. A false flag follows the presumption about the person, as Rabbi Akiva does. Rabbi Tarfon states the test. A true flag likens the case to a blemished priest and a false flag to the son of a divorcee. -/
namespace Talmud.MikvehOrPersonPresumption
open Catalog

def paragraph2 : List String := ["כל", "טהרות", "שנעשו", "על", "גבה", "היה", "ר'", "טרפון", "מטהר", "ור'", "עקיבא", "מטמא", "אמר", "רבי", "טרפון", "מקוה", "זה", "בחזקת", "שלם", "הוא", "עומד", "מספק", "אתה", "בא", "לחסרו", "אל", "תחסרנו", "מספק", "אמר", "רבי", "עקיבא", "אדם", "זה", "בחזקת", "טמא", "הוא", "עומד", "מספק", "אתה", "בא", "לטהרו", "אל", "תטהרנו", "מספק"]
def paragraph3 : List String := ["אמר", "רבי", "טרפון", "משל", "לעומד", "ומקריב", "על", "גבי", "המזבח", "ונודע", "שהוא", "בן", "גרושה", "או", "בן", "חלוצה", "שעבודתו", "כשירה", "אמר", "רבי", "עקיבא", "משל", "לעומד", "ומקריב", "ע\"ג", "המזבח", "ונודע", "שהוא", "בעל", "מום", "שעבודתו", "פסולה"]
def paragraph4 : List String := ["אמר", "רבי", "טרפון", "אתה", "דימיתו", "לבעל", "מום", "ואני", "דמיתיו", "לבן", "גרושה", "או", "לבן", "חלוצה", "נראה", "למי", "דומה", "אי", "דומה", "לבן", "גרושה", "ולבן", "חלוצה", "נדוננו", "כבן", "גרושה", "או", "כבן", "חלוצה", "אם", "דומה", "לבעל", "מום", "נדוננו", "כבעל", "מום"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev ruledPure (followMikveh : Bool) := followMikveh
abbrev serviceValid (likeBlemished : Bool) := !likeBlemished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 7).take 1 = ["טרפון"]) else
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 6 = ["מקוה", "זה", "בחזקת", "שלם", "הוא", "עומד"] ∧
     (words.drop 31).take 6 = ["אדם", "זה", "בחזקת", "טמא", "הוא", "עומד"]) ∧
    (ruledPure a ≠ ruledPure b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 105).take 7 = ["אם", "דומה", "לבעל", "מום", "נדוננו", "כבעל", "מום"]) ∧
    (serviceValid b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MikvehOrPersonPresumption
