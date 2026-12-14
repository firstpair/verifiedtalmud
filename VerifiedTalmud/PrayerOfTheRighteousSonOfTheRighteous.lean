import VerifiedTalmud.Catalog
/-! 64a:8–9. The flag marks a righteous person whose father was righteous. Rabbi Yitzḥak (the Amora) explains that Isaac, son of Abraham, was answered, since such a prayer outweighs that of a righteous child of a wicked parent. Rabbi Ami says Abraham and Sarah were tumtumin; the statement is about them, not Isaac. -/
namespace Talmud.PrayerOfTheRighteousSonOfTheRighteous
open Catalog

def paragraph8 : List String := ["אמר", "רבי", "יצחק", "יצחק", "אבינו", "עקור", "היה", "שנאמר", "(בראשית", "כה,", "כא)", "ויעתר", "יצחק", "לה'", "לנכח", "אשתו", "על", "אשתו", "לא", "נאמר", "אלא", "לנוכח", "מלמד", "ששניהם", "עקורים", "היו", "א\"ה", "ויעתר", "לו", "ויעתר", "להם", "מיבעי", "ליה", "לפי", "שאינו", "דומה", "תפלת", "צדיק", "בן", "צדיק", "לתפלת", "צדיק", "בן", "רשע"]
def paragraph9 : List String := ["א\"ר", "יצחק", "מפני", "מה", "היו", "אבותינו", "עקורים", "מפני", "שהקב\"ה", "מתאוה", "לתפלתן", "של", "צדיקים", "א\"ר", "יצחק", "למה", "נמשלה", "תפלתן", "של", "צדיקים", "כעתר", "מה", "עתר", "זה", "מהפך", "התבואה", "ממקום", "למקום", "כך", "תפלתן", "של", "צדיקים", "מהפכת", "מדותיו", "של", "הקב\"ה", "ממדת", "רגזנות", "למדת", "רחמנות", "אמר", "רבי", "אמי", "אברהם", "ושרה", "טומטמין", "היו", "שנאמר", "(ישעיהו", "נא,", "א)", "הביטו", "אל", "צור"]

def words : List String := paragraph8 ++ paragraph9
abbrev prayerWeight (sonOfRighteous : Bool) : Nat := if sonOfRighteous then 2 else 1
abbrev wasTumtum (p : Person) : Bool := decide (p = «abraham») || decide (p = «sarah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יצחק"]) else
  if p = «isaac» then decide ((words.drop 3).take 2 = ["יצחק", "אבינו"]) else
  if p = «rabbi-ammi» then decide ((words.drop 85).take 2 = ["רבי", "אמי"]) else
  if p = «abraham» then decide ((words.drop 87).take 1 = ["אברהם"]) else
  if p = «sarah» then decide ((words.drop 88).take 1 = ["ושרה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «isaac» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 33).take 11 = ["לפי", "שאינו", "דומה", "תפלת", "צדיק", "בן", "צדיק", "לתפלת", "צדיק", "בן", "רשע"]) ∧
    (prayerWeight true > prayerWeight false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «isaac» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 87).take 4 = ["אברהם", "ושרה", "טומטמין", "היו"]) ∧
    (wasTumtum «abraham» = true ∧ wasTumtum «sarah» = true ∧ wasTumtum «isaac» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayerOfTheRighteousSonOfTheRighteous
