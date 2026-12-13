import VerifiedTalmud.Catalog
/-! 7:3:8. In common discrete units, if Rabbi Ḥanina’s three belts joined end to end do not encircle the tree, the remaining length exceeds the third belt even after allowing the first two. The account supplies no fixed girth. Given any common unit and the three lengths, an extension suffices exactly when it covers the shortfall. -/
namespace Talmud.ThreeBeltsAtTheCarob
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חֲנִינָא", "כַּד", "סְלָקִת", "לְהָכָא", "נְסִיבִית", "אֵיזוֹרִי", "וְאֵיזוֹרֵיהּ", "דִּבְרִי", "וְאֵיזוֹרֵיהּ", "דְּחַמְרִי", "מִקְפָּא", "בִּירְתָא", "דְּחָרוּבְתֵּיהּ", "דְּאַרְעָא", "דְּיִשְׂרָאֵל", "וְלָא", "מָטוּן.", "קְצִת", "חַד", "חָרוּב", "וּנְגַד", "מְלֹא", "יָדוֹי", "דְּבַשׁ."]

def shortOf (a b c girth : Nat) := a+b+c < girth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 2 = ["רִבִּי", "חֲנִינָא"]) else
  false

theorem textualCase (a b c g : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 6 = ["נְסִיבִית", "אֵיזוֹרִי", "וְאֵיזוֹרֵיהּ", "דִּבְרִי", "וְאֵיזוֹרֵיהּ", "דְּחַמְרִי"] ∧
     (words.drop 17).take 2 = ["וְלָא", "מָטוּן."]) ∧
    (shortOf a b c g → c+1 ≤ g-(a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold shortOf
  omega

theorem consequence (a b c g x : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 12).take 7 = ["מִקְפָּא", "בִּירְתָא", "דְּחָרוּבְתֵּיהּ", "דְּאַרְעָא", "דְּיִשְׂרָאֵל", "וְלָא", "מָטוּן."]) ∧
    (shortOf a b c g → (g ≤ a+b+c+x ↔ g-(a+b+c) ≤ x)) := by
  refine ⟨by decide, ?_⟩
  unfold shortOf
  omega

end Talmud.ThreeBeltsAtTheCarob
