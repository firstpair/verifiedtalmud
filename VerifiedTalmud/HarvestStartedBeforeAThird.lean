import VerifiedTalmud.Catalog
/-! 2:1:11. Rabbi Zeira asks whether Rabbi Meir shares Rabbi Yehuda’s exemption for a harvest begun early. Testing at the start and testing later differ only if the crop crosses the one-third threshold. With maturity in whole units, the start must precede the ceiling of one third of the full amount. The calculation does not settle the attribution that Rabbi Zeira asks about. -/
namespace Talmud.HarvestStartedBeforeAThird
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "בְּעִי", "כְּמַה", "דְּרִבִּי", "יוּדָה", "אָמַר", "הִתְחִיל", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁלִישׁ", "וַאֲפִילוּ", "הֵבִיאָה", "שְׁלִישׁ", "פָּטוּר", "מִן", "הַלֶּקֶט", "וּמִן", "הַשִּׁכְחָה", "וּמִן", "הַפֵּיאָה.", "כֵּן", "רִבִּי", "מֵאִיר", "אָמַר", "הִתְחִיל", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁלִישׁ", "וַאֲפִילוּ", "הֵבִיאָה", "שְׁלִישׁ", "פָּטוּר", "מִן", "הַלֶּקֶט", "וּמִן", "הַשִּׁכְחָה", "וּמִן", "הַפֵּיאָה."]

def early (atStart total : Nat) := 3*atStart < total

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יוּדָה"]) else
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["רִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (a b t : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 8 = ["הִתְחִיל", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁלִישׁ", "וַאֲפִילוּ", "הֵבִיאָה", "שְׁלִישׁ"] ∧
     (words.drop 15).take 7 = ["פָּטוּר", "מִן", "הַלֶּקֶט", "וּמִן", "הַשִּׁכְחָה", "וּמִן", "הַפֵּיאָה."]) ∧
    (a ≤ b → ((early a t ∧ ¬ early b t) ↔ 3*a < t ∧ t ≤ 3*b)) := by
  refine ⟨by decide, ?_⟩
  unfold early
  omega

theorem consequence (n t : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 9 = ["כְּמַה", "דְּרִבִּי", "יוּדָה", "אָמַר", "הִתְחִיל", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁלִישׁ"] ∧
     (words.drop 22).take 9 = ["כֵּן", "רִבִּי", "מֵאִיר", "אָמַר", "הִתְחִיל", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁלִישׁ"]) ∧
    (early n t ↔ n < (t+2)/3) := by
  refine ⟨by decide, ?_⟩
  unfold early
  omega

end Talmud.HarvestStartedBeforeAThird
