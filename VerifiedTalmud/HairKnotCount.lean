import VerifiedTalmud.Catalog
/-! 6:1:3. Rabbi Zeira’s question is answered by counting one item per hair joined. Let c be the count and k the hairs. The same rule at its smallest case. -/
namespace Talmud.HairKnotCount
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "בָעֵי.", "קָשַׁר", "נֵימָא", "לַחֲבֵירָתָהּ.", "אַחַת", "הִיא.", "אַחַת", "לִשְׁתַּיִם", "שְׁתַּיִם", "הֵן.", "לְשָׁלֹֹש", "שָׁלֹשׁ", "הֵן.", "רַב", "יְהוּדָה", "אָמַר.", "זוֹ", "שֶׁהִיא", "יוֹרֶדֶת", "לִטְבּוֹל", "לְנִידָּתָהּ", "קוֹשֶׁרֶת", "שְׂעָרָהּ", "כִּזְנָב", "הַסּוּס.", "לְעוּבְרָה", "וּסְמִיךְ", "עֲלֹי."]

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זְעִירָא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 1 = ["יְהוּדָה"]) else
  false

theorem textualCase (c k : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 7 = ["אַחַת", "לִשְׁתַּיִם", "שְׁתַּיִם", "הֵן.", "לְשָׁלֹֹש", "שָׁלֹשׁ", "הֵן."]) ∧
    (c = k → (k = 2 → c = 2) ∧ (k = 3 → c = 3)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c k : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 5 = ["קָשַׁר", "נֵימָא", "לַחֲבֵירָתָהּ.", "אַחַת", "הִיא."]) ∧
    (c = k → k = 1 → c = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HairKnotCount
