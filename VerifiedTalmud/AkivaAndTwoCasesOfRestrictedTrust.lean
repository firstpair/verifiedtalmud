import VerifiedTalmud.Catalog
/-! 9:4:8–9. The same distinction appears for the convert’s wine and the new ḥaver’s food. Rabbi Yoḥanan’s stringent uniform answer differs from the initial ruling exactly for the person himself when he oversaw preparation. Require agreement between the two observers, as in Rabbi Akiva’s objection, and forbid adding any permission. The only possible common answer is then the stringent one in both cases. -/
namespace Talmud.AkivaAndTwoCasesOfRestrictedTrust
open Catalog

def paragraph8 : List String := ["גֵּר.", "דְּתַנֵּי.", "גֵּר", "שֶׁנִּתְגַּיֵיר", "וְהָיוּ", "לוֹ", "יֵינוֹת.", "וְאָמַר.", "בָּרִי", "לִי", "שֶׁלֹּא", "נִתְנַסֶּךְ", "מֵהֶן.", "בִּזְמַן", "שֶׁנַּעֲשׂוּ", "עַל", "גַּב", "עַצְמָן.", "טְהוֹרִים", "לוֹ", "וּטְמֵאִים", "לָאֲחֵרִים.", "עַל", "גַּב", "אֲחֵרִים.", "טְמֵאִין", "בֵּין", "לוֹ", "וּבֵין", "לָאֲחֵרִים.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "אִם", "טְהוֹרִין", "לוֹ.", "יְהוּ", "טְהוֹרִין", "לָאֲחֵרִים.", "אִם", "טְמֵאִין", "לָאֲחֵרִים.", "טְמֵאִים", "לוֹ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "לְחוֹמָרִין.", "טְמֵאִין", "בֵּין", "לוֹ", "וּבֵין", "לָאֲחֵרִים."]
def paragraph9 : List String := ["עַם", "הָאָרֶץ.", "דְּתַנֵּי.", "עַם", "הָאָרֶץ", "שֶׁנִּתְמַנֶּה", "לִהְיוֹת", "חָבֵר.", "וְהָיוּ", "לוֹ", "טָהֳרוֹת", "וְאָמַר.", "בָּרִי", "לִי", "שֶׁנַּעֲשׂוּ", "בְטַהֲרָה.", "בִּזְמַן", "שֶׁנַּעֲשׂוּ", "עַל", "גַּב", "עַצְמוֹ.", "טְהוֹרוֹת", "לוֹ", "וּטְמֵאוֹת", "לָאֲחֵרִים.", "עַל", "גַּב", "אֲחֵרִים.", "טְמֵאוֹת", "בֵּין", "לוֹ", "בֵין", "לָאֲחֵרִים.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "אִם", "טְהוֹרוֹת", "לוֹ", "טְהוֹרוֹת", "לָאֲחֵרִים.", "אִם", "טְמֵיאוֹת", "לָאֲחֵרִים.", "טְמֵאוֹת", "לוֹ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "חוֹמָרִין.", "טְמֵאוֹת", "בֵּין", "לוֹ", "בֵּין", "לָאֲחֵרִים."]

def words : List String := paragraph8 ++ paragraph9
def firstRule (own observer : Bool) := own && observer
def uniform (own : Bool) := firstRule own true && firstRule own false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 30).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 4 = ["טְהוֹרִים", "לוֹ", "וּטְמֵאִים", "לָאֲחֵרִים."] ∧
     (words.drop 74).take 4 = ["טְהוֹרוֹת", "לוֹ", "וּטְמֵאוֹת", "לָאֲחֵרִים."] ∧
     (words.drop 25).take 5 = ["טְמֵאִין", "בֵּין", "לוֹ", "וּבֵין", "לָאֲחֵרִים."] ∧
     (words.drop 81).take 5 = ["טְמֵאוֹת", "בֵּין", "לוֹ", "בֵין", "לָאֲחֵרִים."]) ∧
    (firstRule x y ≠ uniform x ↔ x = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (own a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 6 = ["אִם", "טְהוֹרִין", "לוֹ.", "יְהוּ", "טְהוֹרִין", "לָאֲחֵרִים."] ∧
     (words.drop 94).take 5 = ["אִם", "טְמֵיאוֹת", "לָאֲחֵרִים.", "טְמֵאוֹת", "לוֹ."] ∧
     (words.drop 99).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "חוֹמָרִין."]) ∧
    ((∀ who, a = true → firstRule own who = true) ↔ a = uniform own) := by
  refine ⟨by decide, ?_⟩
  cases own <;> cases a <;> decide

end Talmud.AkivaAndTwoCasesOfRestrictedTrust
