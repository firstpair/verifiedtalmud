import VerifiedTalmud.Catalog
/-! 4:3:5. Compare only the quoted holiday dispute over delivery. The House of Shammai bars both timings. The House of Hillel permits them under the quoted rule. Distinguish ordinary delivery from eating at the table. Carry forward the requirement to inform the guest from the opening mishna. Even an informed guest must be accustomed to the table. -/
namespace Talmud.TheUsualGuestAndTheTwoSacredDays
open Catalog

def words : List String := ["כֵּנִי", "מַתְנִיתָא", "לֹא", "[יִתְּנֵם]", "בְּשַׁבָּת", "דְּתַנֵּינָן", "תַּמָּן", "בֵּית", "שַׁמַּיי", "אוֹמְרִים", "אֵין", "מוֹלִיכִין", "חַלָּה", "וּמַתָּנוֹת", "לַכֹּהֵן", "בְּיוֹם", "טוֹב", "בֵּין", "שֶׁהוּרְמוּ", "מֵאֶמֶשׁ", "בֵּין", "שֶׁהוּרְמוּ", "מֵהַיּוֹם", "וּבֵית", "הִלֵּל", "מַתִּירִין.", "הָדָא", "יַלְּפָא", "מִן", "הַהִיא", "וְהַהִיא", "יַלְּפָא", "מִן", "הָדָא.", "הָדָא", "יַלְּפָא", "מִן", "הַהִיא", "הִיא", "יוֹם", "טוֹב", "הִיא", "שַׁבָּת.", "וְהַהִיא", "יַלְּפָא", "מִן", "הָדָא", "בְּלִימּוּדִין", "אֲבָל", "בִּשֶׁאֵין", "לִימּוּדִין", "לָא", "סְלַק", "עָל", "בָּר", "נַשָּׁא", "מֵיכוּל", "פִּיסָּתֵיהּ", "בְּבֵיתֵיהּ", "דְּחַבְרֵיהּ."]

abbrev guest1042 (usual informed : Bool) := usual && informed
abbrev delivery1042 (hillel prior : Bool) := hillel && (prior || !prior)

theorem textualCase (h p : Bool) :
    ((words.drop 10).take 16 = ["אֵין", "מוֹלִיכִין", "חַלָּה", "וּמַתָּנוֹת", "לַכֹּהֵן", "בְּיוֹם", "טוֹב", "בֵּין", "שֶׁהוּרְמוּ", "מֵאֶמֶשׁ", "בֵּין", "שֶׁהוּרְמוּ", "מֵהַיּוֹם", "וּבֵית", "הִלֵּל", "מַתִּירִין."]) ∧
    (delivery1042 h false = delivery1042 h true ∧ delivery1042 true p ≠ delivery1042 false p) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence (u : Bool) :
    ((words.drop 38).take 5 = ["הִיא", "יוֹם", "טוֹב", "הִיא", "שַׁבָּת."] ∧
     (words.drop 47).take 5 = ["בְּלִימּוּדִין", "אֲבָל", "בִּשֶׁאֵין", "לִימּוּדִין", "לָא"]) ∧
    (guest1042 u true = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TheUsualGuestAndTheTwoSacredDays
