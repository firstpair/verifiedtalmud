import VerifiedTalmud.Catalog
/-! 5:3:4. Following recovery by the owner, Judah cannot claim against Levi, but Levi can claim against Reuben. The pair lists claims starting with the last recipient. These are example parties. Rebbi Yose reports the rule that a gift creates no lien. With one sale and one gift exactly the buyer has recourse. The Jerusalem Talmud index uses Yose ben Zevida for plain Rebbi Yose. -/
namespace Talmud.TwoTransfersOfTheStolenField
open Catalog

def words : List String := ["רְאוּבֵן", "שֶׁגָּזַל", "שָׂדֶה", "מִשִּׁמְעוֹן", "וּמְכָרָהּ", "לְלֵוִי", "וְהָלַךְ", "לֵוִי", "וּנְתָנָהּ", "מַתָּנָה", "לִיהוּדָה", "וּבָא", "שִׁמְעוֹן", "וּטְרָפָהּ", "מִיהוּדָה.", "יְהוּדָה", "לֹא", "אָזִיל", "גַּבֵּי", "לֵוִי", "דְּהִיא", "מַתָּנָה.", "לֵוִי", "אָזַל", "גַּבֵּי", "רְאוּבֵן", "דְּהִיא", "מְכִירָה.", "וְלֹא", "מַתָּנָה", "יְהַבְתִּינָּהּ.", "יְכִיל", "הוּא", "מֵימַר", "לֵיהּ.", "בְּעִי", "הֲוֵינָא", "מִיתַּן", "לֵיהּ", "וִישַׁלֵּם", "לִי", "טִיבוּ.", "רְאוּבֵן", "גָּזַל", "שָׂדֶה", "מִשִּׁמְעוֹן", "וּנְתָנָהּ", "מַתָּנָה", "לְלֵוִי", "וְהָלַךְ", "לֵוִי", "וּמְכָרָהּ", "לִיהוּדָה", "וּבָא", "שִׁמְעוֹן", "וּטְרָפָהּ", "מִיהוּדָה.", "יְהוּדָה", "אָזַל", "גַּבֵּי", "לֵוִי", "דְּהוּא", "מְכָרָהּ.", "לֵוִי", "לֹא", "אָזַיל", "גַּבֵּי", "רְאוּבֵן", "דְּהִיא", "מַתָּנָה.", "דָּמַר", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רַבָּנִין.", "אֵין", "שִׁיעְבּוּד", "לְמַתָּנָה."]

abbrev recourse (firstSale secondSale : Bool) := (secondSale,firstSale)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 71).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 15).take 7 = ["יְהוּדָה", "לֹא", "אָזִיל", "גַּבֵּי", "לֵוִי", "דְּהִיא", "מַתָּנָה."] ∧
     (words.drop 22).take 6 = ["לֵוִי", "אָזַל", "גַּבֵּי", "רְאוּבֵן", "דְּהִיא", "מְכִירָה."]) ∧
    (recourse true false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 57).take 6 = ["יְהוּדָה", "אָזַל", "גַּבֵּי", "לֵוִי", "דְּהוּא", "מְכָרָהּ."] ∧
     (words.drop 75).take 3 = ["אֵין", "שִׁיעְבּוּד", "לְמַתָּנָה."]) ∧
    (recourse false true = (true,false) ∧ (recourse s (!s)).1 ≠ (recourse s (!s)).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoTransfersOfTheStolenField
