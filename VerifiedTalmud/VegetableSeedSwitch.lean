import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:5:8. Changing from vegetables to seed requires withholding three morbiot on the earlier maturity branch.
MODEL: Treat the later one-third milestone as the stated exception and consider only a genuine change of intent.
-/
namespace Talmud.VegetableSeedSwitch
open Catalog

def test (early : Prop) (n : Nat) := early → 3≤n

def attribution8 : List String := ["זְרָעוֹ", "לְזֶרַע", "וְחִיֹשֵּׁב", "עָלָיו", "לְיֶרֶק", "בָּאִין", "מַחֲשָׁבָה.", "זְרָעוֹ", "לְיֶרֶק", "וְחִישֵּׁב", "עָלָיו", "לְזֶרַע", "לְעוֹלָם", "אֵין", "מַחֲשֶׁבֶת", "זֶרַע", "חָלָה", "עָלָיו", "אֶלָּא", "אִם", "כֵּן", "מָנַע", "מִמֶּנּוּ", "שָׁלֹשׁ", "מוֹרְבִיּוֹת.", "בְּשֶׁהֵבִיא", "שְׁלִישׁ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "אֲבָל", "הֵבִיא", "שְׁלִישׁ", "לְאַחַר", "רֹאשׁ", "הַשָּׁנָה", "אֲפִילוּ", "לֹא", "מָנַע", "מִמֶּנּוּ", "שָׁלֹשׁ", "מוֹרְבִיּוֹת.", "זְרָעוֹ", "לְזֶרַע", "וְעָשָׂה", "כוּלּוֹ", "קְצָצִין", "גְּמוּרִין", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "זַרְעוֹ", "מִתְעַשֵּׂר", "לְשֶׁעָבַר", "וְיַרְקוֹ", "מִתְעַשֵּׂר", "בִּשְׁעַת", "לְקִיטָתוֹ", "עִישּׂוּרוֹ.", "מִקְצָתוֹ", "עָשָׂה", "קְצָצִין", "גְּמוּרִין", "וּמִקְצָתוֹ", "לֹא", "עָשָׂה", "הָדָא", "הִיא", "צוֹבֵר", "גּוֹרְנוֹ", "לְתוֹכוֹ", "וְנִמְצָא", "מְעַשֵּׂר", "מִזַּרְעוֹ", "עַל", "יַרְקוֹ", "וּמִיַּרְקוֹ", "עַל", "זַרְעוֹ.", "תַּנָּא", "רִבִּי", "אֶבוּדַמָא", "דְּחֵיפָה", "וַאֲפִילוּ", "לֹא", "עָשָׂה", "כוּלּוֹ", "קְצָצִין", "גְּמוּרִין", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "זַרְעוֹ", "מִתְעַשֵּׂר", "לְשֶׁעָבַר", "יַרְקוֹ", "מִתְעַשֵּׂר", "בִּשְׁעַת", "לְקִיטָתוֹ", "עִשּׂוּרוֹ.", "אָמַר", "רִבִּי", "יוֹסֵה", "וְהוּא", "שֶׁהֵבִיא", "שְׁלִישׁ", "לְמַחֲשֶׁבֶת", "זֶרַע", "אֲבָל", "אִם", "הֵבִיא", "שְׁלִישׁ", "לְמַחֲשֶׁבֶת", "יֶרֶק", "אֵיפְשַׁר", "לוֹמַר", "זַרְעוֹ", "מִתְעַשֵּׂר", "לְשֶׁעָבַר.", "יַרְקוֹ", "מִתְעַשֵּׂר", "בִּשְׁעַת", "לְקִיטָתוֹ", "עִשּׂוּרוֹ", "וְאַתְּ", "אָמַר", "צוֹבֵר", "אֶת", "גּוֹרְנוֹ", "לְתוֹכוֹ", "וְנִמְצָא", "מְעַשֵּׂר", "מִזַּרְעוֹ", "עַל", "יַרְקוֹ", "וּמִיַּרְקוֹ", "עַל", "זַרְעוֹ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-eudaimon-from-haifa» then decide ((attribution8.drop 80).take 3 = ["רִבִּי", "אֶבוּדַמָא", "דְּחֵיפָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution8.drop 101).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  false

theorem criterion (n : Nat) :
    (participant «rebbi-eudaimon-from-haifa» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test False n ∧ ¬test True n ↔ n≤2) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (m n : Nat) (_q : ¬test True n) :
    (participant «rebbi-eudaimon-from-haifa» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test True (n+m) ↔ 3-n≤m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.VegetableSeedSwitch
