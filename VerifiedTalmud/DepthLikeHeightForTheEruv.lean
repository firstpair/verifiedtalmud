import VerifiedTalmud.Catalog
/-! 3:3:4. How can depth be compared with height? An eruv placed deep down would seem out of reach. The first flag marks a deep place, the second that he declares his rest there. The man declares his resting place to be down below, so the eruv is valid. Abba bar Rav Huna is spelled חונה here; the catalog entry spells it הונא. -/
namespace Talmud.DepthLikeHeightForTheEruv
open Catalog

def words : List String := ["אֵיךְ", "אַתְּ", "רוֹאֶה", "עָמוֹק", "כְּגָבוֹהַּ.", "אַבָּא", "בַּר", "רַב", "חוּנָה", "אָמַר.", "בָּאוֹמֵר.", "שְׁבִיתָתוֹ", "תַּחְתָּיו."]

abbrev eruvValid (deep declaresBelow : Bool) : Bool := !deep || declaresBelow

def inPassage (p : Person) : Bool :=
  if p = «abba-b-rab-huna» then decide ((words.drop 5).take 4 = ["אַבָּא", "בַּר", "רַב", "חוּנָה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abba-b-rab-huna» = true ∧
     (words.drop 0).take 5 = ["אֵיךְ", "אַתְּ", "רוֹאֶה", "עָמוֹק", "כְּגָבוֹהַּ."]) ∧
    (eruvValid true false = false ∧ eruvValid false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «abba-b-rab-huna» = true ∧
     (words.drop 11).take 1 = ["שְׁבִיתָתוֹ"]) ∧
    (eruvValid d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DepthLikeHeightForTheEruv
