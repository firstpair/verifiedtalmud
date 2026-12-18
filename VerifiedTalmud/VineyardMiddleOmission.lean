import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 9:3:7. Rabbi Shimon rejects a vineyard below four cubits while the Sages disregard intermediate plants.
MODEL: Test an equally spaced triple against this spacing condition alone. Do not carry it over to burials.
-/
namespace Talmud.VineyardMiddleOmission
open Catalog

def test (v : Person) (x : Nat) := v=«shimon-bar-yochai» ∧ (4≤x)

def attribution7 : List String := ["תַּמָּן", "תַּנִּינָן.", "כֶּרֶם", "שֶׁהוּא", "נָטוּעַ", "עַד", "פָּחוֹת", "מֵאַרְבַּע", "אַמּוֹת.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אֵינוֹ", "כֶרֶם.", "וַחֲכָמִים", "אוֹמְרִים", "כֶּרֶם.", "וְרוֹאִין", "אֶת", "הָאֶמְצָעִיּוֹת", "כְּאִילּוּ", "אֵינָן.", "שִׁמְעוֹן", "בַּר", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כְּשֵׁם", "שֶׁהֵן", "חוֹלְקִין", "כָּאן", "כָּךְ", "הֵן", "חוֹלְקִין", "בִּשְׁכוּנַת", "קְבָרוֹת.", "אָמַר", "רִבִּי", "יוֹנָה.", "וְלֹא", "דַמְיָיא.", "תַּמָּן", "יֵשׁ", "עֲלֵיהֶן", "שְׁכוּנַת", "קְבָרוֹת.", "בְּרַם", "הָכָא", "אֵין", "עָלֶיהָ", "שְׁכוּנַת", "קְבָרוֹת.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְלֹא", "דַמְיָיא.", "תַּמָּן", "מְרוּוָחִין", "וּרְצָפָן", "בְּמַחְלוֹקֶת.", "רְצוּפִין", "וְרִיוְוחָן", "דִּבְרֵי", "הַכֹּל.", "בְּרַם", "הָכָא", "מָהוּ", "פְלִיגִין.", "בְּשֶׁבָּא", "וּמְצָאָן", "רְצוּפִין.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "גַּל", "נָפַל", "עֲלֵיהֶן", "וּרְצָפָן.", "וְרַבָּנָן", "אָמְרֵי.", "מְרוּוָחִין", "הָיוּ", "וּרְצָפָן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-abba» then decide ((attribution7.drop 22).take 3 = ["שִׁמְעוֹן", "בַּר", "בָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 26).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yonah» then decide ((attribution7.drop 38).take 2 = ["רִבִּי", "יוֹנָה."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution7.drop 54).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem criterion (x : Nat) :
    (participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test «shimon-bar-yochai» (x+x) ∧ ¬test «shimon-bar-yochai» x ↔ 2≤x ∧ x<4) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (_h : ¬test «shimon-bar-yochai» x) :
    (participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test «shimon-bar-yochai» (x+y) ↔ 4-x≤y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.VineyardMiddleOmission
