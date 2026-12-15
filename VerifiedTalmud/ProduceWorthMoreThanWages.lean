import VerifiedTalmud.Catalog
/-! 7:4:1. Compare whole units of fruit value with wages. The Sages permit exceeding the wage under this particular test. Measure a dinar and the wage in the same smaller units. Keep the advice about restraint distinct from the legal threshold. -/
namespace Talmud.ProduceWorthMoreThanWages
open Catalog

def words : List String := ["משנה:", "אוֹכֵל", "פּוֹעֵל", "קִישׁוּת", "אֲפִילוּ", "בְדֵינָר", "וְכוֹתֶבֶת", "אֲפִילוּ", "בְדֵינָר.", "רִבִּי", "אֶלְעָזָר", "חַסְמָא", "אוֹמֵר", "לֹא", "יֹאכַל", "פּוֹעֵל", "יוֹתֵר", "עַל", "שְׂכָרוֹ.", "וַחֲכָמִים", "מַתִּירִין", "אֲבָל", "מְלַמְּדִין", "אֶת", "הָאָדָם", "שֶׁלֹּא", "יְהֵא", "רַעַבְתָן", "וִהֵא", "סוֹתֵם", "הַפֶּתַח", "מִלְּפָנָיו.", "קוֹצֵץ", "אָדָם", "עַל", "יְדֵי", "עַצְמוֹ", "עַל", "יְדֵי", "בְנוֹ", "וּבִתּוֹ", "הַגְּדוֹלִים", "עַל", "יְדֵי", "עַבְדוֹ", "וְשִׁפְחָתוֹ", "הַגְּדוֹלִים", "עַל", "יְדֵי", "אִשְׁתּוֹ", "מִפְּנֵי", "שֶׁיֵּשׁ", "בָּהֶן", "דַּעַת.", "אֲבָל", "לֹא", "עַל", "יְדֵי", "בְנוֹ", "וּבִתּוֹ", "הַקְּטַנִּים", "וְלֹא", "עַל", "יְדֵי", "עַבְדוֹ", "וְשִׁפְחָתוֹ", "הַקְּטַנִּים", "וְלֹא", "עַל", "יְדֵי", "בְהֶמְתּוֹ", "מִפְּנֵי", "שֶׁאֵין", "בָּהֶן", "דַּעַת."]

abbrev withinWages (value wage : Nat) : Prop := value ≤ wage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-hisma» then decide ((words.drop 9).take 3 = ["רִבִּי", "אֶלְעָזָר", "חַסְמָא"]) else
  false

theorem textualCase (v w : Nat) :
    (inPassage «rabbi-elazar-hisma» = true ∧
     (words.drop 9).take 12 = ["רִבִּי", "אֶלְעָזָר", "חַסְמָא", "אוֹמֵר", "לֹא", "יֹאכַל", "פּוֹעֵל", "יוֹתֵר", "עַל", "שְׂכָרוֹ.", "וַחֲכָמִים", "מַתִּירִין"]) ∧
    ((withinWages v w ∧ ¬ withinWages (v+1) w) ↔ v = w) := by
  refine ⟨by decide, ?_⟩
  unfold withinWages; omega

theorem consequence (d w : Nat) :
    (inPassage «rabbi-elazar-hisma» = true ∧
     (words.drop 1).take 8 = ["אוֹכֵל", "פּוֹעֵל", "קִישׁוּת", "אֲפִילוּ", "בְדֵינָר", "וְכוֹתֶבֶת", "אֲפִילוּ", "בְדֵינָר."] ∧
     (words.drop 13).take 6 = ["לֹא", "יֹאכַל", "פּוֹעֵל", "יוֹתֵר", "עַל", "שְׂכָרוֹ."]) ∧
    (¬ withinWages d w ↔ w < d) := by
  refine ⟨by decide, ?_⟩
  unfold withinWages; omega

end Talmud.ProduceWorthMoreThanWages
