import VerifiedTalmud.Catalog
/-! 1:2:4. On the view that the offering is not rejected, before retraction only the priest who performs the service himself supplies the alternative described here. In his example the self-service alternative is unavailable. Retraction is necessary even on the retained-offering view, without resolving which attribution of that view is correct. -/
namespace Talmud.BenAzzaiAndTheWaitingOffering
open Catalog

def words : List String := ["מָאן", "דְּמַחְלֵף", "לֵית", "לֵיהּ", "בְּאִילֵּין", "קִישׁוּאַיָיה.", "כְּמָאן", "דָּמַר.", "לֹא", "נִדְחֵית", "חַטָּאתוֹ.", "מִי", "מְקַבְּלָהּ", "הֵימֶינּוּ.", "יַמְתִּין", "עַד", "שֶׁיַּחְזְרוּ", "בָהֶן", "בֵּית", "דִּין.", "אֶלָּא", "כְשֶׁהָיָה", "כֹהֵן", "עָבַד", "וְהִקְרִיב", "וְכִיפֵּר.", "הָיָה", "שִׁמְעוֹן", "בֶּן", "עַזַּאי.", "מִי", "מְקַבְּלָהּ", "מִמֶּנּוּ.", "יַמְתִּין", "עַד", "שֶׁיַּחְזְרוּ", "בָהֶן", "בֵּית", "דִּין.", "כְּמָאן", "דָּמַר.", "לֹא", "נִדְחֵית", "חַטָּאתוֹ."]

abbrev canProceed1062 (retained retracted selfService : Bool) := retained && (retracted || selfService)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 27).take 3 = ["שִׁמְעוֹן", "בֶּן", "עַזַּאי."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 6).take 5 = ["כְּמָאן", "דָּמַר.", "לֹא", "נִדְחֵית", "חַטָּאתוֹ."] ∧
     (words.drop 14).take 6 = ["יַמְתִּין", "עַד", "שֶׁיַּחְזְרוּ", "בָהֶן", "בֵּית", "דִּין."] ∧
     (words.drop 20).take 6 = ["אֶלָּא", "כְשֶׁהָיָה", "כֹהֵן", "עָבַד", "וְהִקְרִיב", "וְכִיפֵּר."]) ∧
    (canProceed1062 true false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 26).take 4 = ["הָיָה", "שִׁמְעוֹן", "בֶּן", "עַזַּאי."] ∧
     (words.drop 30).take 9 = ["מִי", "מְקַבְּלָהּ", "מִמֶּנּוּ.", "יַמְתִּין", "עַד", "שֶׁיַּחְזְרוּ", "בָהֶן", "בֵּית", "דִּין."]) ∧
    (canProceed1062 true r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BenAzzaiAndTheWaitingOffering
