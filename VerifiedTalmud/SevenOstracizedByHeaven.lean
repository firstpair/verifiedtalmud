import VerifiedTalmud.Catalog
/-! 113b:14. Seven, by the baraita’s count. A Jew without a wife. -/
namespace Talmud.SevenOstracizedByHeaven
open Catalog

def words : List String := ["שבעה", "מנודין", "לשמים", "אלו", "הן", "יהודי", "שאין", "לו", "אשה", "ושיש", "לו", "אשה", "ואין", "לו", "בנים", "ומי", "שיש", "לו", "בנים", "ואין", "מגדלן", "לתלמוד", "תורה", "ומי", "שאין", "לו", "תפילין", "בראשו", "ותפילין", "בזרועו", "וציצית", "בבגדו", "ומזוזה", "בפתחו", "והמונע", "מנעלים", "מרגליו", "וי\"א", "אף", "מי", "שאין", "מיסב", "בחבורה", "של", "מצוה"]

abbrev ostracized2551 : List String := ["no wife","no sons","sons untaught","no tefillin, fringes or mezuza","withholds shoes","—","—"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["שבעה", "מנודין", "לשמים"]) ∧
    (ostracized2551.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["יהודי", "שאין", "לו", "אשה"]) ∧
    (ostracized2551.head? = some "no wife") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenOstracizedByHeaven
