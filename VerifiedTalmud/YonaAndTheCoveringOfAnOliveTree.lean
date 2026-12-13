import VerifiedTalmud.Catalog
/-! 2:3:4. Rabbi Yona reports the question about straw and soil. Where both materials protect, the test for protection alone gives different results exactly when the materials differ in promoting growth. With one purely protective cover and one growth-promoting cover, a rule using only whether the tree is covered cannot agree with the stated distinction in both cases. -/
namespace Talmud.YonaAndTheCoveringOfAnOliveTree
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן", "הַמְּבַקֵּעַ", "בַּזַּיִת", "לֹא", "יְחַפֶּה", "בֶּעָפָר", "אֲבָל", "מְכַסֶּה", "הוּא", "בָּאֲבָנִים", "וּבַקַּשׁ.", "רִבִּי", "יוֹנָה", "אָמַר", "רִבִּי", "אָבוּנָא", "בָּעֵי", "מַה", "בֵּין", "קַשִּׁין", "וּמַה", "בֵין", "עָפָר.", "קַשִּׁין", "אֵינוֹ", "אֶלָּא", "כְמוֹשִׁיב", "שׁוֹמֵר", "עָפָר", "עוֹשֶׂה", "לָהּ", "טִינָּא", "וְהִיא", "גְדֵילָה", "מַחֲמָתוֹ."]

def guardsOnly (protect grow : Bool) := protect && !grow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 12).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 4).take 8 = ["לֹא", "יְחַפֶּה", "בֶּעָפָר", "אֲבָל", "מְכַסֶּה", "הוּא", "בָּאֲבָנִים", "וּבַקַּשׁ."] ∧
     (words.drop 24).take 5 = ["קַשִּׁין", "אֵינוֹ", "אֶלָּא", "כְמוֹשִׁיב", "שׁוֹמֵר"] ∧
     (words.drop 29).take 7 = ["עָפָר", "עוֹשֶׂה", "לָהּ", "טִינָּא", "וְהִיא", "גְדֵילָה", "מַחֲמָתוֹ."]) ∧
    (guardsOnly true a ≠ guardsOnly true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 18).take 6 = ["מַה", "בֵּין", "קַשִּׁין", "וּמַה", "בֵין", "עָפָר."] ∧
     (words.drop 24).take 5 = ["קַשִּׁין", "אֵינוֹ", "אֶלָּא", "כְמוֹשִׁיב", "שׁוֹמֵר"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ g, f true = guardsOnly true g) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h false).symm.trans (h true); contradiction

end Talmud.YonaAndTheCoveringOfAnOliveTree
