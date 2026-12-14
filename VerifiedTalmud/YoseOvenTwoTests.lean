import VerifiedTalmud.Catalog
/-! 3:2:3. Use independent flags for satisfaction of the heating and enclosure tests. Only the selection of the criterion is modeled. Holding structure fixed, a change in the heating assessment can affect only the Sabbath comparison. -/
namespace Talmud.YoseOvenTwoTests
open Catalog

def words : List String := ["רִבִּי", "מָנָא", "מֵיקַל", "לִנְשַׁיָיא", "דְשָׁטְחָן", "בִּגְדֵּיהוֹן", "לַאֲוִירָה", "דְתַנּוּרָא.", "רִבִּי", "יוּדָן", "בֵּירִבִּי", "יִשְׁמָעֵאל", "הוֹרֵי", "מִדּוֹחַק", "מִיגְרוֹף", "תַּנּוּרָא", "וּמִיתַּן", "תְּלָתָא", "כַפִּין", "וּמִירְמֵי", "עֲלֵיהוֹן.", "וּבִלְחוּד", "לֹא", "יָדְעִין", "מְגִירְיַית.", "אָמַר", "רִבִּי", "יוֹסֵי.", "בְּשַׁבָּת", "אַתָּה", "מְהַלֵּךְ", "אַחַר", "הֶסֵּיקוֹ.", "וּבְטוּמְאָה", "אַתְּ", "מְהַלֵּךְ", "אַחַר", "גִּיפוּפוֹ."]

inductive Question where
 | sabbath | impurity
 deriving DecidableEq
def selected (q : Question) (heat enclosure : Bool) := if q = .sabbath then heat else enclosure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 27).take 1 = ["יוֹסֵי."]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 25).take 8 = ["אָמַר", "רִבִּי", "יוֹסֵי.", "בְּשַׁבָּת", "אַתָּה", "מְהַלֵּךְ", "אַחַר", "הֶסֵּיקוֹ."] ∧
     (words.drop 33).take 5 = ["וּבְטוּמְאָה", "אַתְּ", "מְהַלֵּךְ", "אַחַר", "גִּיפוּפוֹ."]) ∧
    (selected .sabbath h s ≠ selected .impurity h s ↔ h ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (h s : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 28).take 5 = ["בְּשַׁבָּת", "אַתָּה", "מְהַלֵּךְ", "אַחַר", "הֶסֵּיקוֹ."] ∧
     (words.drop 33).take 5 = ["וּבְטוּמְאָה", "אַתְּ", "מְהַלֵּךְ", "אַחַר", "גִּיפוּפוֹ."]) ∧
    (selected .sabbath h s ≠ selected .sabbath (!h) s ∧ selected .impurity h s = selected .impurity (!h) s) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.YoseOvenTwoTests
