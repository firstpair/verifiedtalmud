import VerifiedTalmud.Catalog
import VerifiedTalmud.ExtensionRight
/-! 3:9:1. Use a common unit for one handbreadth. Assume undisturbed use for possession. La reports the extension test in Yannai’s name, with qualifying width retained. Assume only the length changes. Even a target farther out along that dimension leaves the original width short of the threshold. -/
namespace Talmud.OneHandbreadthOfProjection
open Catalog

def words : List String := ["משנה:", "זִיז", "עַד", "טֶפַח", "יֵשׁ", "לוֹ", "חֲזָקָה", "וְיָכוֹל", "לְמַחוֹת.", "פָּחוּת", "מִטֶּפַח", "אֵין", "לוֹ", "חֲזָקָה", "וְאֵינוֹ", "יָכוֹל", "לְמַחוֹת."]
def context3s9p2 : List String := ["הלכה:", "זִיז", "עַד", "טֶפַח", "יֵשׁ", "לוֹ", "חֲזָקָה", "כול׳.", "רִבִּי", "לָא", "בְשֵׁם", "רִבִּי", "יַנַּאי.", "זִיז", "הַיּוֹצֵא", "[עַד]", "טֶפַח", "מוֹצִיאוֹ", "אַתְּ", "אֲפִילוּ", "כַמָּה.", "לִמְשׁוֹךְ", "כַּמָּה.", "נָתַן", "ר׳", "הוֹשַׁעְיָה.", "בְּחוֹלֵק", "אֶת", "בֵּיתוֹ."]


open ExtensionRight
def protest (w u : Nat) := u ≤ w

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((context3s9p2.drop 8).take 2 = ["רִבִּי", "לָא"]) else
  if p = «rabbi-yannai» then decide ((context3s9p2.drop 10).take 3 = ["בְשֵׁם", "רִבִּי", "יַנַּאי."]) else
  false

theorem acquiredRight (w u l : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 1).take 8 = ["זִיז", "עַד", "טֶפַח", "יֵשׁ", "לוֹ", "חֲזָקָה", "וְיָכוֹל", "לְמַחוֹת."]) ∧
    (protest w u ↔ ∀ k, mayExtend «rabbi-yannai» w u l (l+k)) := by
  refine ⟨by decide, ?_⟩
  exact (ExtensionRight.universal u w l).symm

theorem tooNarrow (w u l k : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 9).take 8 = ["פָּחוּת", "מִטֶּפַח", "אֵין", "לוֹ", "חֲזָקָה", "וְאֵינוֹ", "יָכוֹל", "לְמַחוֹת."]) ∧
    (w < u → ¬ protest w u ∧ ¬ mayExtend «rabbi-yannai» w u l (l+k)) := by
  refine ⟨by decide, ?_⟩
  simp [protest, mayExtend] <;> omega

end Talmud.OneHandbreadthOfProjection
