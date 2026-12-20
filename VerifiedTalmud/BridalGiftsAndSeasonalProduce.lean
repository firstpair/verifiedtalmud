import VerifiedTalmud.Catalog
/-! 9:5:1, 9:5:2, 9:5:3. Read the opening rule for gifts of unspecified destination. Keep the later distinctions for gifts expressly meant to accompany her or for use in her father’s house. Treat the meal as qualifying in this account. Size alone does not say that the gifts were intended to accompany her. The reported loss is compatible with two classes in the model. Compare the following explanation by Perira to Rabbi Yehuda HaNasi concerning radishes in a different season. Given an elapsed interval before delivery, only a bound on the starting time follows. The count of containers supplies no growth rate for flax or olives. -/
namespace Talmud.BridalGiftsAndSeasonalProduce
open Catalog

def paragraph1 : List String := ["משנה:", "הַשּׁוֹלֵחַ", "סִבְלוֹנוֹת", "לְבֵית", "חָמִיו", "שִׁילַּח", "שָׁם", "מֵאָה", "מְנָה", "וְאָכַל", "שָׁם", "סְעוּדַת", "חָתָן", "אֲפִילוּ", "בְדֵינַר", "אֵינָן", "נִיגְבִּין.", "לֹא", "אָכַל", "שָׁם", "סְעוּדַת", "חָתָן", "הֲרֵי", "אֵילּוּ", "נִיגְבִּין.", "שִׁילַּח", "סִיבְלוֹנוֹת", "מְרוּבִּין", "שֶׁיָּבוֹאוּ", "עִמָּהּ", "לְבֵית", "בַּעֲלָהּ", "הֲרֵי", "אֵילּוּ", "נִיגְבִּין.", "סִיבְלוֹנוֹת", "מְמוּעָטִין", "כְּדֵי", "שֶׁתִּשְׁתַּמֵּשׁ", "בָּהֶן", "וְהִיא", "בְבֵית", "אָבִיהָ", "אֵינָן", "נִיגְבִּין."]
def paragraph2 : List String := ["הלכה:", "הַשּׁוֹלֵחַ", "סִבְלוֹנוֹת", "לְבֵית", "חָמִיו", "כול׳.", "חַד", "בַּר", "נַשׁ", "שִׁילַּח", "לָאֲרוּסָתוֹ", "סִבְלוֹנוֹת", "מְרוּבִּין.", "אָמְרוּ", "לֵיהּ", "קְרִיבוֹי.", "לֹא", "תִיטְעוֹם", "תַּמָּן", "כְּלוּם.", "אֲזַל", "וְלָא", "שְׁמַע", "לוֹן", "וַכָל.", "וְנָפַל", "בֵּיתָא", "וּזְכוֹן", "בְּכוּלָּאּ."]
def paragraph3 : List String := ["חַד", "בַּר", "נַשׁ", "שִׁילַּח", "לָאֲרוּסָתוֹ", "עֶשְׂרִים", "וְאַרְבַּע", "קָרְיוֹת", "מִינֵי", "חַרְת", "בֵּין", "פֶּסַח", "לָעֲצֶרֶת.", "וְלֹא", "אִיתְקַשֵּׁי", "לָרַבָּנִן", "אֶלָּא", "מְנָן", "אַייתֵי", "זֶרַע", "דְכִיתָּן", "וְזֵיתִין."]
def context9s5p4 : List String := ["רִבִּי", "פְּרִירָא", "אוֹקִיר", "לְרִבִּי", "יְהוּדָה", "נְשִׂיָיא", "תְּרֵין", "פּוּגְלִין", "בֵּין", "רֵישׁ", "שַׁתָּא", "לְצוֹמָא", "וַהֲוָה", "פֻקֵי", "שִׁמִיטְתָא", "וַהֲוָה", "אִית", "בּוֹן", "טְעוּנָא", "דְּגַמְלָא.", "אֲמַר", "לֵיהּ", "רִבִּי.", "לֵית", "אִינּוּן", "אֲסִירִין.", "לָאו", "סְפִחִין", "אִינּוּן.", "אֲמַר", "לֵיהּ", "בְּפֻקֵי", "שְּׁמִיטְּתָא", "אִיזְדַּרְעוּן.", "בְּאוֹתָהּ", "שָׁעָה", "הִתִּיר", "רִבִּי", "לִיקַח", "יָרָק", "מוֹצָאֵי", "שְׁבִיעִית", "מִיַּד."]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

inductive Destination where
  | unspecified | newHome | fathersHouse
  deriving DecidableEq
def recoverable (d : Destination) (meal : Bool) :=
  match d with
  | .unspecified => !meal
  | .newHome => true
  | .fathersHouse => false
def possibleOrigin (start gap presentDay closeDay : Nat) :=
  0 < gap ∧ start + gap ≤ presentDay ∧ presentDay < closeDay

def inPassage (p : Person) : Bool :=
  if p = «rebbi-perira» then decide ((context9s5p4.drop 0).take 2 = ["רִבִּי", "פְּרִירָא"]) else
  if p = «rabi» then decide ((context9s5p4.drop 3).take 3 = ["לְרִבִּי", "יְהוּדָה", "נְשִׂיָיא"]) else
  false

theorem destination (d : Destination) :
    ((words.drop 17).take 8 = ["לֹא", "אָכַל", "שָׁם", "סְעוּדַת", "חָתָן", "הֲרֵי", "אֵילּוּ", "נִיגְבִּין."] ∧
     (words.drop 28).take 4 = ["שֶׁיָּבוֹאוּ", "עִמָּהּ", "לְבֵית", "בַּעֲלָהּ"] ∧
     (words.drop 37).take 8 = ["כְּדֵי", "שֶׁתִּשְׁתַּמֵּשׁ", "בָּהֶן", "וְהִיא", "בְבֵית", "אָבִיהָ", "אֵינָן", "נִיגְבִּין."]) ∧
    (recoverable d true ≠ recoverable d false ↔ d = .unspecified) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem adviceIgnored (d : Destination) :
    ((words.drop 61).take 4 = ["לֹא", "תִיטְעוֹם", "תַּמָּן", "כְּלוּם."] ∧
     (words.drop 65).take 5 = ["אֲזַל", "וְלָא", "שְׁמַע", "לוֹן", "וַכָל."] ∧
     (words.drop 70).take 4 = ["וְנָפַל", "בֵּיתָא", "וּזְכוֹן", "בְּכוּלָּאּ."]) ∧
    (recoverable d true = false ↔ d = .unspecified ∨ d = .fathersHouse) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem sourceInSeason (d p f : Nat) :
    (inPassage «rebbi-perira» = true ∧
     inPassage «rabi» = true ∧
     (context9s5p4.drop 31).take 3 = ["בְּפֻקֵי", "שְּׁמִיטְּתָא", "אִיזְדַּרְעוּן."] ∧
     (words.drop 79).take 8 = ["עֶשְׂרִים", "וְאַרְבַּע", "קָרְיוֹת", "מִינֵי", "חַרְת", "בֵּין", "פֶּסַח", "לָעֲצֶרֶת."] ∧
     (words.drop 91).take 5 = ["מְנָן", "אַייתֵי", "זֶרַע", "דְכִיתָּן", "וְזֵיתִין."]) ∧
    ((∃ s, possibleOrigin s d p f) ↔ 0 < d ∧ d ≤ p ∧ p < f) := by
  refine ⟨by decide, ?_⟩
  unfold possibleOrigin
  constructor
  · rintro ⟨s, h⟩
    omega
  · intro h
    exact ⟨0, by omega⟩

end Talmud.BridalGiftsAndSeasonalProduce
