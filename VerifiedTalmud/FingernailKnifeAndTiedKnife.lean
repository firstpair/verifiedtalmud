import VerifiedTalmud.Catalog
/-! 8:1:6–7. The first flag selects Abba Shaul’s name (false: the name מריצה); the second and third mark the reasons given for each name, a shape like a fingernail and quick dispatch of the stone. The first flag marks that it is tied, the second the knife’s own status. Tied to it, the object takes the knife’s status. -/
namespace Talmud.FingernailKnifeAndTiedKnife
open Catalog

def paragraph6 : List String := ["אַבָּא", "שָׁאוּל", "הָיָה", "קוֹרֵא", "אוֹתָן", "צִפּוֹרֶן.", "מָאן", "דְּאָמַר", "צִפּוֹרֶן.", "שֶׁהוּא", "דוֹמֶה", "לַצִּיפּוֹרֶן.", "מָאן", "דְּאָמַר", "מְרִיצָה.", "שֶׁהִיא", "מְרִיצָה", "אֶת", "הָאֶבֶן", "[לְבֵית", "הַקְּבָרוֹת.]"]
def paragraph7 : List String := ["תַּנֵּי.", "הַסַּכִּין", "קְשׁוּרָה", "לוֹ", "הֲרֵי", "זוֹ", "כְמוֹתָהּ."]

def words : List String := paragraph6 ++ paragraph7
abbrev nameFits (callsItFingernail shapedLikeNail dispatchesStone : Bool) := if callsItFingernail then shapedLikeNail else dispatchesStone
abbrev sharesStatus (tied knifeStatus : Bool) := tied && knifeStatus

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 0).take 4 = ["אַבָּא", "שָׁאוּל", "הָיָה", "קוֹרֵא"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 0).take 6 = ["אַבָּא", "שָׁאוּל", "הָיָה", "קוֹרֵא", "אוֹתָן", "צִפּוֹרֶן."]) ∧
    (nameFits true s d = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (k : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 22).take 6 = ["הַסַּכִּין", "קְשׁוּרָה", "לוֹ", "הֲרֵי", "זוֹ", "כְמוֹתָהּ."]) ∧
    (sharesStatus true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.FingernailKnifeAndTiedKnife
