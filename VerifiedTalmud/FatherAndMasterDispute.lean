import VerifiedTalmud.Catalog
/-! 1:2:24. The pair records whether the betrothal to the second man takes effect and whether the master’s prior claim prevails. A true argument selects the view of Rabbi Yose son of Rabbi Yehuda. The Sages reverse both components. The model covers only this sale followed by a betrothal. -/
namespace Talmud.FatherAndMasterDispute
open Catalog

def words : List String := ["מְכָרָהּ", "לָזֶה", "וְקִידְּשָׁהּ", "לָזֶה", "שִׂיחֵק", "הָאָב", "בָּאָדוֹן.", "דִּבְרֵי", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה.", "וַחֲכָמִים", "אוֹמְרִים.", "לֹא", "שִׂיחֵק", "הָאָב", "בָּאָדוֹן.", "נַעֲשֶׂה", "כְּאוֹמֵר", "לְאִשָּׁה.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם.", "אִילּוּ", "הָאוֹמֵר", "לְאִשָּׁה.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם.", "וּבָא", "אַחֵר", "וְקִידְּשָׁהּ", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם", "שֶׁמָּא", "אֵינָהּ", "מְקוּדֶּשֶׁת", "לַשֵּׁינִי.", "מֵעַכְשָׁיו", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם.", "אִילּוּ", "הָאוֹמֵר", "לְאִשָּׁה.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "מֵעַכְשָׁיו", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם", "וּבָא", "אַחֵר", "וְקִידְּשָׁהּ", "בְּתוֹךְ", "שְׁלֹשִׁים", "יוֹם", "שֶׁמָּא", "אֵינָהּ", "מְקוּדֶּשֶׁת", "לִשְׁנֵיהֶן.", "מִכְּבָר", "לִכְשֶׁיִּרְצֶה.", "הַכֹּל", "מוֹדִין", "שֶׁאִם", "הִשִּׂיאָהּ", "שֶׁשִּׂיחֵק", "הָאָב", "בָּאָדוֹן."]

abbrev outcome (yoseView : Bool) : Bool × Bool := (yoseView, !yoseView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 9).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 7 = ["מְכָרָהּ", "לָזֶה", "וְקִידְּשָׁהּ", "לָזֶה", "שִׂיחֵק", "הָאָב", "בָּאָדוֹן."]) ∧
    (outcome true = (true, false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 12).take 6 = ["וַחֲכָמִים", "אוֹמְרִים.", "לֹא", "שִׂיחֵק", "הָאָב", "בָּאָדוֹן."]) ∧
    (outcome a = outcome b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FatherAndMasterDispute
