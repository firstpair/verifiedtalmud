import VerifiedTalmud.Catalog
/-! 6:4:1. The first flag marks a woman, the second Rebbi Jehudah’s view. He says a man is covered in front and a woman front and back. The Sages say a man is stoned naked but a woman is not. -/
namespace Talmud.CoveringTheOneStoned
open Catalog

def words : List String := ["משנה:", "רָחוֹק", "מִבֵּית", "הַסְּקִילָה", "אַרְבַּע", "אַמּוֹת", "מַפְשִׁיטִין", "אֶת", "בְּגָדָיו.", "הָאִישׁ", "מְכַסִּין", "אוֹתוֹ", "מִלְּפָנָיו", "וְהָאִשָּׁה", "מִלְּפָנֶיהָ", "וּמֵאַחֲרֶיהָ", "דִּבְרֵי", "רַבִּי", "יְהוּדָה.", "וַחֲכָמִים", "אוֹמְרִים", "הָאִישׁ", "נִסְקָל", "עָרוֹם", "וְאֵין", "הָאִשָּׁה", "נִסְקֶלֶת", "עֲרוּמָּה:"]

abbrev covered (woman followsYehuda : Bool) : Bool := woman || followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["דִּבְרֵי", "רַבִּי", "יְהוּדָה."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 10 = ["הָאִישׁ", "מְכַסִּין", "אוֹתוֹ", "מִלְּפָנָיו", "וְהָאִשָּׁה", "מִלְּפָנֶיהָ", "וּמֵאַחֲרֶיהָ", "דִּבְרֵי", "רַבִּי", "יְהוּדָה."]) ∧
    (covered w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 9 = ["וַחֲכָמִים", "אוֹמְרִים", "הָאִישׁ", "נִסְקָל", "עָרוֹם", "וְאֵין", "הָאִשָּׁה", "נִסְקֶלֶת", "עֲרוּמָּה:"]) ∧
    (covered false false = false ∧ covered true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoveringTheOneStoned
