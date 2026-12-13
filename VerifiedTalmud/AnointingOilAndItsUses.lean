import VerifiedTalmud.Catalog
/-! 11b:9. Rabbi Yehuda describes Moses’ oil and the anointing of Aaron and his sons. In an ordinary balance in whole log units, any positive loss before the anointings leaves less than twelve for uses and reserve combined. An unreduced twelve-log reserve would force every loss and use to be zero under ordinary accounting. This is a conditional comparison with the account of miracles, without assigning amounts to particular anointings. -/
namespace Talmud.AnointingOilAndItsUses
open Catalog

def words : List String := ["תניא", "אידך", "(ויקרא", "ח,", "י)", "ויקח", "משה", "את", "שמן", "המשחה", "וימשח", "[את]", "המשכן", "[ואת]", "כל", "אשר", "בו", "רבי", "יהודה", "אומר", "שמן", "המשחה", "שעשה", "משה", "במדבר", "כמה", "נסים", "נעשו", "בו", "מתחלה", "ועד", "סוף", "תחלתו", "לא", "היה", "אלא", "שנים", "עשר", "לוגין", "ראה", "כמה", "יורה", "בולעת", "וכמה", "עקרים", "בולעים", "וכמה", "האור", "שורף", "ובו", "נמשח", "משכן", "וכליו", "ואהרן", "ובניו", "כל", "שבעת", "ימי", "המלואים", "ובו", "נמשחו", "כהנים", "גדולים", "ומלכים"]

def balance (pot roots heat uses left : Nat) := pot+roots+heat+uses+left = 12

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 6).take 1 = ["משה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["רבי", "יהודה"]) else
  if p = «aaron» then decide ((words.drop 53).take 1 = ["ואהרן"]) else
  false

theorem textualCase (p r h a b : Nat) :
    (inPassage «moses» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 32).take 7 = ["תחלתו", "לא", "היה", "אלא", "שנים", "עשר", "לוגין"] ∧
     (words.drop 40).take 9 = ["כמה", "יורה", "בולעת", "וכמה", "עקרים", "בולעים", "וכמה", "האור", "שורף"] ∧
     (words.drop 53).take 6 = ["ואהרן", "ובניו", "כל", "שבעת", "ימי", "המלואים"]) ∧
    (balance p r h a b → 0 < p+r+h → a+b < 12) := by
  refine ⟨by decide, ?_⟩
  unfold balance
  omega

theorem consequence (p r h a : Nat) :
    (inPassage «moses» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 25).take 7 = ["כמה", "נסים", "נעשו", "בו", "מתחלה", "ועד", "סוף"] ∧
     (words.drop 36).take 3 = ["שנים", "עשר", "לוגין"] ∧
     (words.drop 59).take 5 = ["ובו", "נמשחו", "כהנים", "גדולים", "ומלכים"]) ∧
    (balance p r h a 12 → p = 0 ∧ r = 0 ∧ h = 0 ∧ a = 0) := by
  refine ⟨by decide, ?_⟩
  unfold balance
  omega

end Talmud.AnointingOilAndItsUses
