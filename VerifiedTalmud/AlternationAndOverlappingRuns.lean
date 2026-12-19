import VerifiedTalmud.Catalog
/-! 37a:26–27. Record the encounters in order. There are three attacks in alternating positions with a non-attack after each. The baraita applies the resulting warning across species. The question continues on 37b. Three oxen form one run, while the third ox with the donkey and camel gives three species. The runs overlap, so this observation alone does not assign the third event. -/
namespace Talmud.AlternationAndOverlappingRuns
open Catalog

def paragraph26 : List String := ["ת\"ר", "ראה", "שור", "נגח", "חמור", "לא", "נגח", "סוס", "נגח", "גמל", "לא", "נגח", "פרד", "נגח", "ערוד", "לא", "נגח", "נעשה", "מועד", "לסירוגין", "לכל"]
def paragraph27 : List String := ["איבעיא", "להו", "נגח"]

def words : List String := paragraph26 ++ paragraph27
def context37bp1 : List String := ["שור", "שור", "ושור", "חמור", "וגמל", "מהו"]
def context37bp2 : List String := ["האי", "שור", "בתרא", "בתר", "שוורים", "שדינן", "ליה", "ואכתי", "לשוורים", "הוא", "דאייעד", "למידי", "אחרינא", "לא", "אייעד", "או", "דילמא", "האי", "שור", "בתרא", "בתר", "חמור", "וגמל", "שדינן", "ליה", "ואייעד", "ליה", "לכולהו", "מיני"]
inductive Kind where
  | ox | donkey | camel
  deriving DecidableEq
def attacks := [true,false,true,false,true,false]
def victims : List Kind := [.ox,.ox,.ox,.donkey,.camel]

theorem textualCase  :
    ((words.drop 1).take 16 = ["ראה", "שור", "נגח", "חמור", "לא", "נגח", "סוס", "נגח", "גמל", "לא", "נגח", "פרד", "נגח", "ערוד", "לא", "נגח"] ∧
     (words.drop 18).take 3 = ["מועד", "לסירוגין", "לכל"]) ∧
    (attacks.count true = 3 ∧ attacks.take 5 = (attacks.drop 1).map (!·)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["איבעיא", "להו", "נגח"]) ∧
    (((context37bp1.drop 0).take 6 = ["שור", "שור", "ושור", "חמור", "וגמל", "מהו"] ∧ (context37bp2.drop 0).take 7 = ["האי", "שור", "בתרא", "בתר", "שוורים", "שדינן", "ליה"] ∧ (context37bp2.drop 17).take 8 = ["האי", "שור", "בתרא", "בתר", "חמור", "וגמל", "שדינן", "ליה"]) ∧ (victims.take 3 = [.ox,.ox,.ox] ∧ (victims.drop 2).Nodup ∧ (victims.drop 2).length = 3 ∧ victims.length < 3 + 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlternationAndOverlappingRuns
